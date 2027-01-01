theory Unital_Pair
  imports Late_First_Difference Agreement_Of_Powers Dimension_Four_Powers All_Channels
begin

section \<open>Two unital channels that differ late for the first time\<close>

subsection \<open>Averages of permutations\<close>

lemma average_of_permutations:
  fixes g :: "'i \<Rightarrow> 'd::finite \<Rightarrow> 'd"
  assumes I: "finite I" "I \<noteq> {}" and g: "\<And>i. i \<in> I \<Longrightarrow> inj (g i)" and E: "\<And>x y. E x y \<longleftrightarrow> (\<exists>i\<in>I. g i x = y)"
  shows "\<exists>p. stochastic p \<and> support p = E \<and> (\<forall>y. (\<Sum>x\<in>UNIV. p x y) = 1)"
proof -
  define n where "n = real (card I)"
  have n: "n > 0" using I by (simp add: n_def card_gt_0_iff)
  define p where "p x y = (\<Sum>i\<in>I. if g i x = y then 1 else 0) / n" for x y
  have p0: "0 \<le> p x y" for x y unfolding p_def using n by (intro divide_nonneg_pos sum_nonneg) simp_all
  have "(\<Sum>y\<in>UNIV. p x y) = 1" for x
  proof -
    have "(\<Sum>y\<in>UNIV. \<Sum>i\<in>I. if g i x = y then 1 else 0 :: real) = (\<Sum>i\<in>I. \<Sum>y\<in>UNIV. if g i x = y then 1 else 0)" by (rule sum.swap)
    also have "\<dots> = n" by (simp add: n_def)
    finally show ?thesis using n by (simp add: p_def flip: sum_divide_distrib)
  qed
  hence "stochastic p" using p0 by (simp add: stochastic_def)
  moreover have "(\<Sum>x\<in>UNIV. p x y) = 1" for y
  proof -
    have "(\<Sum>x\<in>UNIV. if g i x = y then 1 else 0 :: real) = 1" if i: "i \<in> I" for i
    proof -
      have "surj (g i)" by (rule finite_UNIV_inj_surj[OF finite g[OF i]])
      then obtain z where z: "g i z = y" by (metis surjD)
      have "g i x = y \<longleftrightarrow> x = z" for x using z g[OF i] by (auto simp: inj_eq)
      thus ?thesis by simp
    qed
    hence "(\<Sum>x\<in>UNIV. \<Sum>i\<in>I. if g i x = y then 1 else 0 :: real) = n" by (subst sum.swap) (simp add: n_def)
    thus ?thesis using n by (simp add: p_def flip: sum_divide_distrib)
  qed
  moreover have "support p x y = E x y" for x y
  proof (cases "E x y")
    case True
    then obtain i where i: "i \<in> I" "g i x = y" using E by blast
    have "(if g i x = y then 1 else 0 :: real) \<le> (\<Sum>i\<in>I. if g i x = y then 1 else 0)" by (rule member_le_sum[OF i(1)]) (use I in simp_all)
    hence "p x y > 0" using i n by (simp add: p_def)
    thus ?thesis using True by (simp add: support_def)
  next
    case False
    hence "\<forall>i\<in>I. g i x \<noteq> y" using E by blast
    hence "p x y = 0" by (simp add: p_def)
    thus ?thesis using False by (simp add: support_def)
  qed
  ultimately show ?thesis by blast
qed

lemma classical_unital:
  assumes p: "stochastic p" and c: "\<And>y. (\<Sum>x\<in>UNIV. p x y) = 1"
  shows "unital (classical_kraus p)"
proof -
  have "classical_kraus p (x, y) ** mat 1 ** adj (classical_kraus p (x, y)) = mscale (of_real (p x y)) (unit_matrix (y, y))" for x y
  proof -
    have "complex_of_real (sqrt (p x y)) * of_real (sqrt (p x y)) = of_real (p x y)"
      using p unfolding of_real_mult[symmetric] by (simp add: stochastic_def)
    thus ?thesis by (simp add: classical_kraus_def mult_mscale adj_unit unit_mult vec_eq_iff flip: mult.assoc)
  qed
  hence "kraus_map (classical_kraus p) (mat 1) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. mscale (of_real (p x y)) (unit_matrix (y, y)))"
    unfolding kraus_map_def sum_over_pairs by simp
  also have "\<dots> = (\<Sum>y\<in>UNIV. \<Sum>x\<in>UNIV. mscale (of_real (p x y)) (unit_matrix (y, y)))" by (rule sum.swap)
  also have "\<dots> = (\<Sum>y\<in>UNIV. unit_matrix (y, y))"
  proof (rule sum.cong[OF refl])
    fix y
    have "(\<Sum>x\<in>UNIV. complex_of_real (p x y)) = 1" using c unfolding of_real_sum[symmetric] by simp
    thus "(\<Sum>x\<in>UNIV. mscale (of_real (p x y)) (unit_matrix (y, y))) = unit_matrix (y, y)"
      by (simp add: vec_eq_iff sum_matrix_entry flip: sum_distrib_right)
  qed
  also have "\<dots> = mat 1" by (rule mat_1_units[symmetric])
  finally show ?thesis unfolding unital_def .
qed

subsection \<open>The permutations\<close>

text \<open>The last symbols of $A$, $B$, $C$ go to $a$, $b$, $c$, the symbol $u_j$ goes to $A_0$, and the last of the other $u_t$ goes to $C_0$.\<close>

fun route :: "nat \<Rightarrow> nat \<Rightarrow> place \<times> place \<times> place \<times> nat \<Rightarrow> place \<Rightarrow> place" where
  "route r l (a, b, c, j) (PA i) = (if Suc i < l then PA (Suc i) else a)"
| "route r l (a, b, c, j) (PB i) = (if Suc (Suc i) < l then PB (Suc i) else b)"
| "route r l (a, b, c, j) (PC i) = (if Suc i < l + r then PC (Suc i) else c)"
| "route r l (a, b, c, j) (PU t) = (if t = j then PA 0 else if Suc t < r then PU (Suc t) else PC 0)"

definition routes :: "nat \<Rightarrow> bool \<Rightarrow> (place \<times> place \<times> place \<times> nat) set" where
  "routes r f = {(PA 0, PU 0, PB 0, r), (PU 0, PC 0, PB 0, r - 1), (PU 0, PB 0, PA 0, r)}
    \<union> (\<lambda>t. (PU (Suc t), PU 0, PB 0, t)) ` {t. Suc t < r} \<union> (if f then {(PC 0, PU 0, PB 0, r - 1)} else {})"

text \<open>The last symbols and the symbol $u_{r-1}$ or $u_j$ go to $A_0$, $B_0$, $C_0$, and one of the $u_t$, without repetition.\<close>

definition good_route :: "nat \<Rightarrow> place \<times> place \<times> place \<times> nat \<Rightarrow> bool" where
  "good_route r q \<longleftrightarrow> (case q of (a, b, c, j) \<Rightarrow>
    (j = r \<and> {a, b, c} = {PA 0, PU 0, PB 0} \<or> j = r - 1 \<and> {a, b, c} = {PU 0, PC 0, PB 0} \<or> Suc j < r \<and> {a, b, c} = {PU (Suc j), PU 0, PB 0}) \<and> a \<noteq> b \<and> a \<noteq> c \<and> b \<noteq> c)"

lemma routes_good: "1 \<le> r \<Longrightarrow> q \<in> routes r f \<Longrightarrow> good_route r q"
  by (auto simp: routes_def good_route_def split: if_splits)

lemma route_places:
  assumes "1 \<le> r" "2 \<le> l" "good_route r q" "x \<in> places r l"
  shows "route r l q x \<in> places r l"
proof -
  obtain a b c j where q: "q = (a, b, c, j)" by (cases q)
  have "S \<subseteq> places r l" if "j = r \<and> S = {PA 0, PU 0, PB 0} \<or> j = r - 1 \<and> S = {PU 0, PC 0, PB 0} \<or> Suc j < r \<and> S = {PU (Suc j), PU 0, PB 0}" for S
    using that assms(1,2) by auto
  from this[of "{a, b, c}"] have "{a, b, c} \<subseteq> places r l" using assms(3) unfolding q good_route_def by simp
  thus ?thesis using assms(1,2,4) unfolding q by (cases x) auto
qed

lemma route_inj:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and q: "good_route r q"
  shows "inj_on (route r l q) (places r l)"
proof -
  obtain a b c j where q': "q = (a, b, c, j)" by (cases q)
  have d: "a \<noteq> b" "a \<noteq> c" "b \<noteq> c" using q by (simp_all add: q' good_route_def)
  have j: "j = r \<and> {a, b, c} = {PA 0, PU 0, PB 0} \<or> j = r - 1 \<and> {a, b, c} = {PU 0, PC 0, PB 0} \<or> Suc j < r \<and> {a, b, c} = {PU (Suc j), PU 0, PB 0}"
    using q by (simp add: q' good_route_def)
  have "\<forall>s\<in>S. position s = 0"
    if "j = r \<and> S = {PA 0, PU 0, PB 0} \<or> j = r - 1 \<and> S = {PU 0, PC 0, PB 0} \<or> Suc j < r \<and> S = {PU (Suc j), PU 0, PB 0}" for S
    using that by auto
  from this[OF j] have p0: "position a = 0" "position b = 0" "position c = 0" by simp_all
  have np: "a \<noteq> PA (Suc i)" "a \<noteq> PB (Suc i)" "a \<noteq> PC (Suc i)" "b \<noteq> PA (Suc i)" "b \<noteq> PB (Suc i)" "b \<noteq> PC (Suc i)"
    "c \<noteq> PA (Suc i)" "c \<noteq> PB (Suc i)" "c \<noteq> PC (Suc i)" for i using p0 by auto
  have "route r l (a, b, c, j) (PU t) \<notin> S" if "t < r" "j = r \<and> S = {PA 0, PU 0, PB 0} \<or> j = r - 1 \<and> S = {PU 0, PC 0, PB 0} \<or> Suc j < r \<and> S = {PU (Suc j), PU 0, PB 0}" for t S
    using that r by auto
  from this[OF _ j] have U: "route r l q (PU t) \<notin> {a, b, c}" if "t < r" for t using that unfolding q' .
  have U2: "s = t" if "route r l q (PU s) = route r l q (PU t)" "s < r" "t < r" for s t using that unfolding q' by (auto split: if_splits)
  have U3: "position (route r l q (PU t)) = 0" for t unfolding q' by simp
  have n: "route r l q z \<in> {a, b, c} \<or> position (route r l q z) \<noteq> 0" if "\<forall>t. z \<noteq> PU t" for z
    using that unfolding q' by (cases z) simp_all
  have sep: "route r l q z \<noteq> route r l q (PU t)" if "\<forall>t. z \<noteq> PU t" "t < r" for z t
  proof
    assume e: "route r l q z = route r l q (PU t)"
    show False using n[OF that(1)] U[OF that(2)] U3[of t] unfolding e by blast
  qed
  show ?thesis
  proof (rule inj_onI)
    fix x y assume x: "x \<in> places r l" and y: "y \<in> places r l" and e: "route r l q x = route r l q y"
    consider s t where "x = PU s" "y = PU t" | s where "x = PU s" "\<forall>t. y \<noteq> PU t" | t where "\<forall>s. x \<noteq> PU s" "y = PU t" | "\<forall>s. x \<noteq> PU s" "\<forall>t. y \<noteq> PU t" by blast
    thus "x = y"
    proof cases
      case 1 thus ?thesis using U2 e x y by simp
    next
      case 2 thus ?thesis using sep[OF 2(2), of s] e x by simp
    next
      case 3 thus ?thesis using sep[OF 3(1), of t] e y by simp
    next
      case 4
      note e' = e[unfolded q']
      show ?thesis
      proof (cases x)
        case (PA i) show ?thesis using 4(2) x y e' d p0 unfolding PA by (cases y) (auto split: if_splits)
      next
        case (PB i) show ?thesis using 4(2) x y e' d p0 unfolding PB by (cases y) (auto split: if_splits)
      next
        case (PC i) show ?thesis using 4(2) x y e' d p0 unfolding PC by (cases y) (auto split: if_splits)
      next
        case (PU i) thus ?thesis using 4(1) by blast
      qed
    qed
  qed
qed

lemma arrows_are_routes:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and x: "x \<in> places r l"
  shows "arrows r l f x z \<longleftrightarrow> (\<exists>q\<in>routes r f. route r l q x = z)"
proof
  assume "\<exists>q\<in>routes r f. route r l q x = z"
  then obtain q where "q \<in> routes r f" "route r l q x = z" by blast
  thus "arrows r l f x z" using r l x by (cases x) (auto simp: routes_def split: if_splits)
next
  let ?q0 = "(PA 0, PU 0, PB 0, r)" and ?q1 = "(PU 0, PC 0, PB 0, r - 1)" and ?q2 = "(PU 0, PB 0, PA 0, r)" and ?q3 = "(PC 0, PU 0, PB 0, r - 1)"
  have q: "?q0 \<in> routes r f" "?q1 \<in> routes r f" "?q2 \<in> routes r f" "f \<Longrightarrow> ?q3 \<in> routes r f" "\<And>t. Suc t < r \<Longrightarrow> (PU (Suc t), PU 0, PB 0, t) \<in> routes r f"
    by (auto simp: routes_def)
  assume a: "arrows r l f x z"
  show "\<exists>q\<in>routes r f. route r l q x = z"
  proof (cases x)
    case (PA i)
    show ?thesis
    proof (cases "Suc i < l")
      case True thus ?thesis using a PA q(1) by (intro bexI[of _ ?q0]) simp_all
    next
      case False
      then consider "z = PA 0" | "z = PU 0" | t where "z = PU (Suc t)" "Suc t < r" | "f" "z = PC 0" using a PA by simp (metis not0_implies_Suc)
      thus ?thesis
      proof cases
        case 1 thus ?thesis using False PA q(1) by (intro bexI[of _ ?q0]) simp_all
      next
        case 2 thus ?thesis using False PA q(2) by (intro bexI[of _ ?q1]) simp_all
      next
        case 3 thus ?thesis using False PA q(5)[OF 3(2)] by (intro bexI[of _ "(PU (Suc t), PU 0, PB 0, t)"]) simp_all
      next
        case 4 thus ?thesis using False PA q(4)[OF 4(1)] by (intro bexI[of _ ?q3]) simp_all
      qed
    qed
  next
    case (PB i)
    show ?thesis
    proof (cases "Suc (Suc i) < l")
      case True thus ?thesis using a PB q(1) by (intro bexI[of _ ?q0]) simp_all
    next
      case False
      then consider "z = PB 0" | "z = PU 0" | "z = PC 0" using a PB by auto
      thus ?thesis
      proof cases
        case 1 thus ?thesis using False PB q(3) by (intro bexI[of _ ?q2]) simp_all
      next
        case 2 thus ?thesis using False PB q(1) by (intro bexI[of _ ?q0]) simp_all
      next
        case 3 thus ?thesis using False PB q(2) by (intro bexI[of _ ?q1]) simp_all
      qed
    qed
  next
    case (PC i)
    show ?thesis
    proof (cases "Suc i < l + r")
      case True thus ?thesis using a PC q(1) by (intro bexI[of _ ?q0]) simp_all
    next
      case False
      then consider "z = PB 0" | "z = PA 0" using a PC by auto
      thus ?thesis
      proof cases
        case 1 thus ?thesis using False PC q(1) by (intro bexI[of _ ?q0]) simp_all
      next
        case 2 thus ?thesis using False PC q(3) by (intro bexI[of _ ?q2]) simp_all
      qed
    qed
  next
    case (PU t)
    have t: "t < r" using x PU by simp
    show ?thesis
    proof (cases "z = PA 0")
      case True
      show ?thesis
      proof (cases "Suc t < r")
        case 1: True
        show ?thesis by (rule bexI[OF _ q(5)[OF 1]]) (simp add: PU True)
      next
        case 2: False
        hence "t = r - 1" using t by simp
        thus ?thesis using PU True q(2) by (intro bexI[of _ ?q1]) simp_all
      qed
    next
      case False
      hence "z = (if Suc t < r then PU (Suc t) else PC 0)" using a PU by (auto split: if_splits)
      thus ?thesis using PU t q(1) by (intro bexI[of _ ?q0]) simp_all
    qed
  qed
qed

lemma unital_channel_of_arrows:
  fixes h :: "'d::finite \<Rightarrow> place"
  assumes r: "1 \<le> r" and l: "2 \<le> l" and h: "bij_betw h UNIV (places r l)"
  shows "\<exists>p. stochastic p \<and> support p = (\<lambda>x y. arrows r l f (h x) (h y)) \<and> unital (classical_kraus p)"
proof -
  have hV: "h x \<in> places r l" and hi: "h x = h y \<longleftrightarrow> x = y" for x y using h by (auto simp: bij_betw_def inj_eq)
  have inv: "h (inv h v) = v" if "v \<in> places r l" for v using h that by (intro f_inv_into_f) (simp add: bij_betw_def)
  define g where "g q x = inv h (route r l q (h x))" for q x
  have hg: "h (g q x) = route r l q (h x)" if "q \<in> routes r f" for q x unfolding g_def by (rule inv[OF route_places[OF r l routes_good[OF r that] hV]])
  have "finite (routes r f)"
  proof -
    have "finite {t. Suc t < r}" by (rule finite_subset[of _ "{..<r}"]) auto
    thus ?thesis by (simp add: routes_def)
  qed
  moreover have "routes r f \<noteq> {}" by (simp add: routes_def)
  moreover have "inj (g q)" if q: "q \<in> routes r f" for q
  proof (rule injI)
    fix x y assume "g q x = g q y"
    hence "route r l q (h x) = route r l q (h y)" using hg[OF q] by metis
    thus "x = y" using inj_onD[OF route_inj[OF r l routes_good[OF r q]] _ hV hV] hi by blast
  qed
  moreover have "arrows r l f (h x) (h y) \<longleftrightarrow> (\<exists>q\<in>routes r f. g q x = y)" for x y
    unfolding arrows_are_routes[OF r l hV] using hg hi by metis
  ultimately obtain p where p: "stochastic p" "support p = (\<lambda>x y. arrows r l f (h x) (h y))" "\<forall>y. (\<Sum>x\<in>UNIV. p x y) = 1"
    using average_of_permutations[of "routes r f" g "\<lambda>x y. arrows r l f (h x) (h y)"] by blast
  have "unital (classical_kraus p)" by (rule classical_unital[OF p(1)]) (use p(3) in blast)
  thus ?thesis using p by blast
qed

theorem unital_pair_late_difference:
  assumes r: "1 \<le> r" and l: "(2 * r + 1) * (r + 2) \<le> l" and d: "CARD('d::finite) = 3 * l + 2 * r - 1"
  shows "\<exists>p q :: 'd \<Rightarrow> 'd \<Rightarrow> real. stochastic p \<and> stochastic q \<and> unital (classical_kraus p) \<and> unital (classical_kraus q) \<and>
    (\<forall>k<(r + 2) * l. power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
    power_system (classical_kraus p) ((r + 2) * l) \<noteq> power_system (classical_kraus q) ((r + 2) * l)"
proof -
  have "1 * 2 \<le> (2 * r + 1) * (r + 2)" by (rule mult_le_mono) simp_all
  hence l2: "2 \<le> l" using l by linarith
  obtain h :: "'d \<Rightarrow> place" where h: "bij_betw h UNIV (places r l)"
    using finite_same_card_bij[of "UNIV :: 'd set" "places r l"] card_places(1)[of l r] card_places(2)[of r l] d l2 by auto
  have hV: "h x \<in> places r l" for x using h by (auto simp: bij_betw_def)
  have sur: "\<exists>x. v = h x" if "v \<in> places r l" for v using h that by (auto simp: bij_betw_def)
  let ?E = "arrows r l False" and ?F = "arrows r l True"
  obtain p q :: "'d \<Rightarrow> 'd \<Rightarrow> real" where p: "stochastic p" "support p = (\<lambda>x y. ?E (h x) (h y))" "unital (classical_kraus p)"
    and q: "stochastic q" "support q = (\<lambda>x y. ?F (h x) (h y))" "unital (classical_kraus q)"
    using unital_channel_of_arrows[OF r l2 h, of False] unital_channel_of_arrows[OF r l2 h, of True] by blast
  have t: "common_output (\<lambda>x y. arrows r l f (h x) (h y)) k x y \<longleftrightarrow> common_output (arrows r l f) k (h x) (h y)" for f k x y
    by (rule common_output_transport[OF h]) (rule arrows_places[OF r l2])
  have sys: "power_system (classical_kraus p) k = power_system (classical_kraus q) k \<longleftrightarrow> (\<forall>x y. common_output ?E k (h x) (h y) = common_output ?F k (h x) (h y))" if "1 \<le> k" for k
    unfolding classical_systems_eq_iff[OF p(1) q(1) that] p(2) q(2) fun_eq_iff t ..
  have "power_system (classical_kraus p) k = power_system (classical_kraus q) k" if k: "k < (r + 2) * l" for k
  proof (cases "k = 0")
    case False
    hence "1 \<le> k" by simp
    thus ?thesis unfolding sys[OF \<open>1 \<le> k\<close>] using relations_agree[OF r l2 k hV hV] by simp
  qed simp
  moreover have "power_system (classical_kraus p) ((r + 2) * l) \<noteq> power_system (classical_kraus q) ((r + 2) * l)"
  proof -
    obtain x y where "x \<in> places r l" "y \<in> places r l" "common_output ?F ((r + 2) * l) x y" "\<not> common_output ?E ((r + 2) * l) x y"
      using relations_differ[OF r l] by blast
    moreover have "1 \<le> (r + 2) * l" using l2 by (cases l) simp_all
    ultimately show ?thesis unfolding sys[OF \<open>1 \<le> (r + 2) * l\<close>] using sur by metis
  qed
  ultimately show ?thesis using p(1,3) q(1,3) by blast
qed

end

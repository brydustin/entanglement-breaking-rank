theory Equal_Or_Orthogonal_Axes
  imports Axis_Pairs
begin

section \<open>Two axes are equal or orthogonal\<close>

text \<open>The real vectors $g$ and $h$ are, up to a factor, the real and the imaginary part of the vector of
minors of one plane.  The other planes of the finite set $N$ have the axes $a_k,b_k$.\<close>

definition val :: "real ^ 'n \<Rightarrow> real ^ 'n::finite \<Rightarrow> real ^ 'n \<Rightarrow> complex" where "val g h x = Complex (g \<bullet> x) (h \<bullet> x)"

lemma val_linear: "val g h (x + y) = val g h x + val g h y" "val g h (x - y) = val g h x - val g h y" "val g h (c *\<^sub>R x) = of_real c * val g h x"
  by (simp_all add: val_def complex_eq_iff inner_add_right inner_diff_right)

definition axis_system :: "'k set \<Rightarrow> ('k \<Rightarrow> real ^ 6) \<Rightarrow> ('k \<Rightarrow> real ^ 6) \<Rightarrow> real ^ 6 \<Rightarrow> real ^ 6 \<Rightarrow> bool" where
  "axis_system N a b g h \<longleftrightarrow> finite N \<and> g \<bullet> g = 3 \<and> h \<bullet> h = 3 \<and> g \<bullet> h = 0 \<and>
     (\<forall>k\<in>N. a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and> cmod (val g h (a k)) = 1 \<and> cmod (val g h (b k)) = 1 \<and>
        Im (val g h (a k) * cnj (val g h (b k))) \<noteq> 0 \<and> \<bar>Im (val g h (a k) * cnj (val g h (b k)))\<bar> < 1) \<and>
     (\<forall>k\<in>N. \<forall>l\<in>N. k \<noteq> l \<longrightarrow> pair_rule (a k \<bullet> a l) (a k \<bullet> b l) (b k \<bullet> a l) (b k \<bullet> b l)
        (val g h (a k)) (val g h (b k)) (val g h (a l)) (val g h (b l))) \<and>
     (\<forall>x y. Im (val g h x * cnj (val g h y)) =
        (\<Sum>k\<in>N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y))))"

definition axes :: "'k set \<Rightarrow> ('k \<Rightarrow> real ^ 6) \<Rightarrow> ('k \<Rightarrow> real ^ 6) \<Rightarrow> 'k \<Rightarrow> real ^ 6 \<Rightarrow> real ^ 6 \<Rightarrow> bool" where
  "axes N a b k c d \<longleftrightarrow> k \<in> N \<and> (c = a k \<and> d = b k \<or> c = b k \<and> d = a k)"

lemma axes_swap: "axes N a b k c d \<Longrightarrow> axes N a b k d c"
  unfolding axes_def by blast

lemma axis_systemD:
  assumes "axis_system N a b g h"
  shows "finite N" "g \<bullet> g = 3" "h \<bullet> h = 3" "g \<bullet> h = 0"
    and "k \<in> N \<Longrightarrow> a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and> cmod (val g h (a k)) = 1 \<and> cmod (val g h (b k)) = 1 \<and>
        Im (val g h (a k) * cnj (val g h (b k))) \<noteq> 0 \<and> \<bar>Im (val g h (a k) * cnj (val g h (b k)))\<bar> < 1"
    and "k \<in> N \<Longrightarrow> l \<in> N \<Longrightarrow> k \<noteq> l \<Longrightarrow> pair_rule (a k \<bullet> a l) (a k \<bullet> b l) (b k \<bullet> a l) (b k \<bullet> b l)
        (val g h (a k)) (val g h (b k)) (val g h (a l)) (val g h (b l))"
    and "Im (val g h x * cnj (val g h y)) =
        (\<Sum>k\<in>N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)))"
proof -
  note A = assms[unfolded axis_system_def]
  note B = A[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  show "finite N" "g \<bullet> g = 3" "h \<bullet> h = 3" "g \<bullet> h = 0"
    by (rule A[THEN conjunct1] A[THEN conjunct2, THEN conjunct1] A[THEN conjunct2, THEN conjunct2, THEN conjunct1] A[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])+
  show "k \<in> N \<Longrightarrow> a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and> cmod (val g h (a k)) = 1 \<and> cmod (val g h (b k)) = 1 \<and>
        Im (val g h (a k) * cnj (val g h (b k))) \<noteq> 0 \<and> \<bar>Im (val g h (a k) * cnj (val g h (b k)))\<bar> < 1"
    by (rule B[THEN conjunct1, rule_format])
  show "k \<in> N \<Longrightarrow> l \<in> N \<Longrightarrow> k \<noteq> l \<Longrightarrow> pair_rule (a k \<bullet> a l) (a k \<bullet> b l) (b k \<bullet> a l) (b k \<bullet> b l)
        (val g h (a k)) (val g h (b k)) (val g h (a l)) (val g h (b l))"
    by (rule B[THEN conjunct2, THEN conjunct1, rule_format])
  show "Im (val g h x * cnj (val g h y)) =
        (\<Sum>k\<in>N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)))"
    by (rule B[THEN conjunct2, THEN conjunct2, rule_format])
qed

lemma axesD:
  assumes A: "axis_system N a b g h" and k: "axes N a b k c d"
  shows "c \<bullet> c = 1" "d \<bullet> d = 1" "c \<bullet> d = 0" "cmod (val g h c) = 1" "cmod (val g h d) = 1" "Im (val g h c * cnj (val g h d)) \<noteq> 0"
proof -
  have N: "k \<in> N" using k unfolding axes_def by blast
  have B: "a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and> cmod (val g h (a k)) = 1 \<and> cmod (val g h (b k)) = 1 \<and>
        Im (val g h (a k) * cnj (val g h (b k))) \<noteq> 0"
    using axis_systemD(5)[OF A N] by blast
  have sw: "Im (val g h (b k) * cnj (val g h (a k))) \<noteq> 0"
  proof -
    have "Im (val g h (b k) * cnj (val g h (a k))) = - Im (val g h (a k) * cnj (val g h (b k)))" by simp
    thus ?thesis using B by linarith
  qed
  have ba: "b k \<bullet> a k = 0" using B inner_commute[of "b k" "a k"] by metis
  let ?G = "\<lambda>c d. c \<bullet> c = 1 \<and> d \<bullet> d = 1 \<and> c \<bullet> d = 0 \<and> cmod (val g h c) = 1 \<and> cmod (val g h d) = 1 \<and> Im (val g h c * cnj (val g h d)) \<noteq> 0"
  have G: "?G (a k) (b k)" "?G (b k) (a k)" using B ba sw by blast+
  have "c = a k \<and> d = b k \<or> c = b k \<and> d = a k" using k unfolding axes_def by blast
  hence "?G c d"
  proof (elim disjE conjE)
    assume e: "c = a k" "d = b k"
    show ?thesis unfolding e by (rule G)
  next
    assume e: "c = b k" "d = a k"
    show ?thesis unfolding e by (rule G)
  qed
  thus "c \<bullet> c = 1" "d \<bullet> d = 1" "c \<bullet> d = 0" "cmod (val g h c) = 1" "cmod (val g h d) = 1" "Im (val g h c * cnj (val g h d)) \<noteq> 0"
    by blast+
qed

lemma axes_pair:
  assumes A: "axis_system N a b g h" and k: "axes N a b k c d" and l: "axes N a b l c' d'" and kl: "k \<noteq> l" and nz: "c \<bullet> c' \<noteq> 0"
  shows "c \<bullet> d' = 0" "d \<bullet> c' = 0" "d \<bullet> d' = 0" "c \<bullet> c' = Re (val g h c * cnj (val g h c'))"
proof -
  have N: "k \<in> N" "l \<in> N" using k l unfolding axes_def by blast+
  have R: "pair_rule (a k \<bullet> a l) (a k \<bullet> b l) (b k \<bullet> a l) (b k \<bullet> b l) (val g h (a k)) (val g h (b k)) (val g h (a l)) (val g h (b l))"
    by (rule axis_systemD(6)[OF A N kl])
  have "c \<bullet> d' = 0 \<and> d \<bullet> c' = 0 \<and> d \<bullet> d' = 0 \<and> c \<bullet> c' = Re (val g h c * cnj (val g h c'))"
  proof -
    note r = R[unfolded pair_rule_def, THEN conjunct1, rule_format] R[unfolded pair_rule_def, THEN conjunct2, THEN conjunct1, rule_format]
      R[unfolded pair_rule_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format] R[unfolded pair_rule_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
    have "c = a k \<and> d = b k \<or> c = b k \<and> d = a k" "c' = a l \<and> d' = b l \<or> c' = b l \<and> d' = a l" using k l unfolding axes_def by blast+
    thus ?thesis
    proof (elim disjE conjE)
      assume e: "c = a k" "d = b k" "c' = a l" "d' = b l"
      show ?thesis using r(1)[OF nz[unfolded e]] unfolding e by (elim conjE) (intro conjI; assumption)
    next
      assume e: "c = a k" "d = b k" "c' = b l" "d' = a l"
      show ?thesis using r(2)[OF nz[unfolded e]] unfolding e by (elim conjE) (intro conjI; assumption)
    next
      assume e: "c = b k" "d = a k" "c' = a l" "d' = b l"
      show ?thesis using r(3)[OF nz[unfolded e]] unfolding e by (elim conjE) (intro conjI; assumption)
    next
      assume e: "c = b k" "d = a k" "c' = b l" "d' = a l"
      show ?thesis using r(4)[OF nz[unfolded e]] unfolding e by (elim conjE) (intro conjI; assumption)
    qed
  qed
  thus "c \<bullet> d' = 0" "d \<bullet> c' = 0" "d \<bullet> d' = 0" "c \<bullet> c' = Re (val g h c * cnj (val g h c'))" by blast+
qed

lemma axes_exist:
  assumes A: "axis_system N a b g h" and nz: "Im (val g h x * cnj (val g h y)) \<noteq> 0"
  shows "\<exists>k c d. axes N a b k c d \<and> c \<bullet> x \<noteq> 0 \<and> d \<bullet> y \<noteq> 0"
proof (rule ccontr)
  assume no: "\<not> ?thesis"
  have "Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)) = 0" if "k \<in> N" for k
  proof -
    have "axes N a b k (a k) (b k)" "axes N a b k (b k) (a k)" using that unfolding axes_def by blast+
    hence e: "(a k \<bullet> x) * (b k \<bullet> y) = 0" "(b k \<bullet> x) * (a k \<bullet> y) = 0" using no unfolding mult_eq_0_iff by blast+
    show ?thesis unfolding e by simp
  qed
  hence "(\<Sum>k\<in>N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y))) = 0"
    by (intro sum.neutral ballI)
  moreover have "Im (val g h x * cnj (val g h y)) = (\<Sum>k\<in>N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)))"
    by (rule axis_systemD(7)[OF A])
  ultimately show False using nz by simp
qed

lemma inner_zero_commute: "x \<bullet> y = 0 \<Longrightarrow> y \<bullet> x = 0" for x y :: "real ^ 'n"
  by (simp add: inner_commute)

lemma unit_vectors_equal:
  fixes x y :: "real ^ 'n"
  assumes "x \<bullet> x = 1" "y \<bullet> y = 1" "(x \<bullet> y)\<^sup>2 = 1"
  shows "x = y \<or> x = - y"
proof -
  have "x \<bullet> y = 1 \<or> x \<bullet> y = - 1" using assms(3) by (simp add: power2_eq_1_iff)
  hence "(x - y) \<bullet> (x - y) = 0 \<or> (x + y) \<bullet> (x + y) = 0"
    using assms(1,2) by (auto simp: inner_simps inner_commute[of y x])
  thus ?thesis unfolding inner_eq_zero_iff by (auto simp: eq_neg_iff_add_eq_0)
qed

lemma units_re_im:
  assumes "cmod u = 1" "cmod v = 1"
  shows "(Re (u * cnj v))\<^sup>2 + (Im (u * cnj v))\<^sup>2 = 1"
  unfolding cmod_power2[symmetric] norm_mult using assms by simp

lemma orthogonal_list:
  fixes xs :: "(real ^ 'n) list"
  assumes "sorted_wrt (\<lambda>u v. u \<bullet> v = 0) xs" "0 \<notin> set xs"
  shows "pairwise orthogonal (set xs) \<and> distinct xs"
  using assms
proof (induct xs)
  case (Cons x xs)
  hence "\<forall>y\<in>set xs. x \<bullet> y = 0" "x \<noteq> 0" by auto
  hence "x \<notin> set xs" by (metis inner_eq_zero_iff)
  thus ?case using Cons by (auto simp: pairwise_insert orthogonal_def inner_commute)
qed simp

lemma six_orthogonal_vectors:
  fixes r :: "real ^ 6"
  assumes s: "sorted_wrt (\<lambda>u v. u \<bullet> v = 0) xs" and l: "length xs = 6" and nz: "0 \<notin> set xs" and r: "\<And>x. x \<in> set xs \<Longrightarrow> r \<bullet> x = 0"
  shows "r = 0"
proof (rule ccontr)
  assume r0: "r \<noteq> 0"
  have o: "pairwise orthogonal (set xs)" and d: "distinct xs" using orthogonal_list[OF s nz] by blast+
  have "r \<notin> set xs" using r r0 by (metis inner_eq_zero_iff)
  have "pairwise orthogonal (insert r (set xs))"
    unfolding pairwise_insert using o r by (simp add: orthogonal_def inner_commute)
  hence "independent (insert r (set xs))" using nz r0 by (intro pairwise_orthogonal_independent) auto
  hence "card (insert r (set xs)) \<le> 6" using independent_bound[of "insert r (set xs)"] by simp
  moreover have "card (insert r (set xs)) = 7" using \<open>r \<notin> set xs\<close> d l by (simp add: distinct_card)
  ultimately show False by simp
qed

text \<open>A vector with the same products as its value lies in the span of two others.\<close>

lemma triangle_coplanar:
  fixes x y d :: "real ^ 'n"
  assumes u: "x \<bullet> x = 1" "y \<bullet> y = 1" "d \<bullet> d = 1" "cmod X = 1" "cmod Y = 1" "cmod D = 1"
    and p: "x \<bullet> y = Re (X * cnj Y)" "d \<bullet> x = Re (D * cnj X)" "d \<bullet> y = Re (D * cnj Y)" and i: "Im (X * cnj Y) \<noteq> 0"
  shows "\<exists>\<alpha> \<beta>. d = \<alpha> *\<^sub>R x + \<beta> *\<^sub>R y"
proof -
  define \<alpha> \<beta> where "\<alpha> = Im (D * cnj Y) / Im (X * cnj Y)" and "\<beta> = Im (X * cnj D) / Im (X * cnj Y)"
  have D: "D = of_real \<alpha> * X + of_real \<beta> * Y"
  proof -
    have "Im (X * cnj Y) * \<alpha> = Im (D * cnj Y)" "Im (X * cnj Y) * \<beta> = Im (X * cnj D)" using i by (simp_all add: \<alpha>_def \<beta>_def)
    hence "Im (X * cnj Y) * Re D = Im (X * cnj Y) * (\<alpha> * Re X + \<beta> * Re Y)" "Im (X * cnj Y) * Im D = Im (X * cnj Y) * (\<alpha> * Im X + \<beta> * Im Y)"
      by (simp_all, algebra+)
    hence "Re D = \<alpha> * Re X + \<beta> * Re Y" "Im D = \<alpha> * Im X + \<beta> * Im Y" using i mult_left_cancel by blast+
    thus ?thesis by (simp add: complex_eq_iff)
  qed
  have n: "(Re X)\<^sup>2 + (Im X)\<^sup>2 = 1" "(Re Y)\<^sup>2 + (Im Y)\<^sup>2 = 1" "(Re D)\<^sup>2 + (Im D)\<^sup>2 = 1" using u(4-6) by (simp_all add: cmod_power2[symmetric])
  have rd: "Re D = \<alpha> * Re X + \<beta> * Re Y" "Im D = \<alpha> * Im X + \<beta> * Im Y" unfolding D by simp_all
  let ?v = "d - (\<alpha> *\<^sub>R x + \<beta> *\<^sub>R y)"
  have "?v \<bullet> ?v = d \<bullet> d + \<alpha>\<^sup>2 * (x \<bullet> x) + \<beta>\<^sup>2 * (y \<bullet> y) - 2 * \<alpha> * (d \<bullet> x) - 2 * \<beta> * (d \<bullet> y) + 2 * \<alpha> * \<beta> * (x \<bullet> y)"
    by (simp add: inner_simps inner_commute[of x d] inner_commute[of y d] inner_commute[of y x] power2_eq_square algebra_simps)
  also have "\<dots> = ((Re D)\<^sup>2 + (Im D)\<^sup>2) + \<alpha>\<^sup>2 * ((Re X)\<^sup>2 + (Im X)\<^sup>2) + \<beta>\<^sup>2 * ((Re Y)\<^sup>2 + (Im Y)\<^sup>2) - 2 * \<alpha> * (Re D * Re X + Im D * Im X)
      - 2 * \<beta> * (Re D * Re Y + Im D * Im Y) + 2 * \<alpha> * \<beta> * (Re X * Re Y + Im X * Im Y)"
    unfolding n u p by simp
  also have "\<dots> = 0" unfolding rd by algebra
  finally have "?v = 0" unfolding inner_eq_zero_iff .
  hence "d = \<alpha> *\<^sub>R x + \<beta> *\<^sub>R y" by simp
  thus ?thesis by blast
qed

theorem axes_equal_or_orthogonal:
  assumes A: "axis_system N a b g h" and k2: "axes N a b i2 a2 b2" and k3: "axes N a b i3 a3 b3" and i23: "i2 \<noteq> i3" and nz: "a2 \<bullet> a3 \<noteq> 0"
  shows "a2 = a3 \<or> a2 = - a3"
proof (rule ccontr)
  assume ne: "\<not> (a2 = a3 \<or> a2 = - a3)"
  let ?f = "val g h"
  note P = axes_pair[OF A] and D = axesD[OF A]
  note p23 = P[OF k2 k3 i23 nz]
  have i: "Im (?f x * cnj (?f y)) \<noteq> 0"
    if "axes N a b k x x'" "axes N a b l y y'" "x \<bullet> y = Re (?f x * cnj (?f y))" "\<not> (x = y \<or> x = - y)" for k l x x' y y'
  proof
    assume "Im (?f x * cnj (?f y)) = 0"
    hence "(x \<bullet> y)\<^sup>2 = 1" using units_re_im[OF D(4)[OF that(1)] D(4)[OF that(2)]] unfolding that(3) by simp
    thus False using unit_vectors_equal[OF D(1)[OF that(1)] D(1)[OF that(2)]] that(4) by blast
  qed
  obtain i4 a4 b4 where k4: "axes N a b i4 a4 b4" and n42: "a4 \<bullet> a2 \<noteq> 0" and n43: "b4 \<bullet> a3 \<noteq> 0"
    using axes_exist[OF A i[OF k2 k3 p23(4) ne]] by blast
  have i42: "i4 \<noteq> i2"
  proof
    assume "i4 = i2"
    hence "a4 = a2 \<and> b4 = b2 \<or> a4 = b2 \<and> b4 = a2" using k4 k2 unfolding axes_def by auto
    thus False using n42 n43 p23(2) D(3)[OF k2] by (auto simp: inner_commute)
  qed
  have i43: "i4 \<noteq> i3"
  proof
    assume "i4 = i3"
    hence "a4 = a3 \<and> b4 = b3 \<or> a4 = b3 \<and> b4 = a3" using k4 k3 unfolding axes_def by auto
    thus False using n42 n43 p23(1) D(3)[OF k3] by (auto simp: inner_commute)
  qed
  note p42 = P[OF k4 k2 i42 n42] and p43 = P[OF axes_swap[OF k4] k3 i43 n43]
  have ne42: "\<not> (a4 = a2 \<or> a4 = - a2)"
  proof
    assume "a4 = a2 \<or> a4 = - a2"
    hence "a4 \<bullet> a3 = a2 \<bullet> a3 \<or> a4 \<bullet> a3 = - (a2 \<bullet> a3)" by auto
    thus False using p43(2) nz by simp
  qed
  obtain i5 c d where k5: "axes N a b i5 c d" and n54: "c \<bullet> a4 \<noteq> 0" and n52: "d \<bullet> a2 \<noteq> 0"
    using axes_exist[OF A i[OF k4 k2 p42(4) ne42]] by blast
  have i54: "i5 \<noteq> i4"
  proof
    assume "i5 = i4"
    hence "c = a4 \<and> d = b4 \<or> c = b4 \<and> d = a4" using k5 k4 unfolding axes_def by auto
    thus False using n54 n52 p42(2) D(3)[OF k4] by (auto simp: inner_commute)
  qed
  have i52: "i5 \<noteq> i2"
  proof
    assume "i5 = i2"
    hence "c = a2 \<and> d = b2 \<or> c = b2 \<and> d = a2" using k5 k2 unfolding axes_def by auto
    thus False using n54 n52 p42(1) D(3)[OF k2] by (auto simp: inner_commute)
  qed
  have i53: "i5 \<noteq> i3"
  proof
    assume "i5 = i3"
    hence "c = a3 \<and> d = b3 \<or> c = b3 \<and> d = a3" using k5 k3 unfolding axes_def by auto
    thus False using n54 n52 p23(1) p43(3) by (auto simp: inner_commute)
  qed
  note p54 = P[OF k5 k4 i54 n54] and p52 = P[OF axes_swap[OF k5] k2 i52 n52]
  show False
  proof (cases "d \<bullet> a3 = 0")
    case False
    note p53 = P[OF axes_swap[OF k5] k3 i53 False]
    obtain \<alpha> \<beta> where e: "d = \<alpha> *\<^sub>R a2 + \<beta> *\<^sub>R a3"
      using triangle_coplanar[OF D(1)[OF k2] D(1)[OF k3] D(2)[OF k5] D(4)[OF k2] D(4)[OF k3] D(5)[OF k5] p23(4) p52(4) p53(4) i[OF k2 k3 p23(4) ne]] by blast
    have "d \<bullet> b4 = \<alpha> * (b4 \<bullet> a2) + \<beta> * (b4 \<bullet> a3)" unfolding e by (simp add: inner_simps inner_commute)
    hence "\<beta> = 0" using p54(3) p42(2) n43 by simp
    hence "d \<bullet> a4 = \<alpha> * (a4 \<bullet> a2)" unfolding e by (simp add: inner_commute)
    hence "\<alpha> = 0" using p54(2) n42 by simp
    thus False using e \<open>\<beta> = 0\<close> n52 by simp
  next
    case True
    define g3 where "g3 = a3 \<bullet> b4"
    define a3' d0 c0 where "a3' = a3 - g3 *\<^sub>R b4" and "d0 = d - (d \<bullet> b3) *\<^sub>R b3" and "c0 = c - (c \<bullet> b3) *\<^sub>R b3"
    have cm: "b4 \<bullet> a2 = 0" "b4 \<bullet> b2 = 0" "a4 \<bullet> b2 = 0" "a4 \<bullet> a3 = 0" "a4 \<bullet> b3 = 0" "b4 \<bullet> b3 = 0" "b2 \<bullet> a3 = 0" "b2 \<bullet> b3 = 0" "a2 \<bullet> b3 = 0"
      "d \<bullet> b2 = 0" "d \<bullet> a4 = 0" "d \<bullet> b4 = 0" "c \<bullet> a2 = 0" "c \<bullet> b2 = 0" "c \<bullet> b4 = 0" "a3 \<bullet> b3 = 0" "a4 \<bullet> b4 = 0" "c \<bullet> d = 0" "d \<bullet> a3 = 0"
      using p42 p43 p23 p52 p54 D(3)[OF k3] D(3)[OF k4] D(3)[OF k5] True by blast+
    note cm' = cm cm[THEN inner_zero_commute]
    have n1: "b4 \<bullet> b4 = 1" "a4 \<bullet> a4 = 1" "b3 \<bullet> b3 = 1" "b2 \<bullet> b2 = 1" "a3 \<bullet> a3 = 1" "c \<bullet> c = 1" using D(1,2)[OF k4] D(1,2)[OF k3] D(2)[OF k2] D(1)[OF k5] by blast+
    have cb: "(c \<bullet> b3) * (d \<bullet> b3) = 0"
    proof (cases "c \<bullet> b3 = 0")
      case False
      show ?thesis using P(2)[OF k5 axes_swap[OF k3] i53 False] by simp
    qed simp
    have a3n: "a3' \<bullet> a3' = 1 - g3\<^sup>2" unfolding a3'_def inner_simps n1 g3_def by (simp add: inner_commute power2_eq_square)
    have "a3' \<noteq> 0"
    proof
      assume "a3' = 0"
      hence "a3 = g3 *\<^sub>R b4" by (simp add: a3'_def)
      hence "a2 \<bullet> a3 = g3 * (b4 \<bullet> a2)" by (simp add: inner_commute)
      thus False using nz cm(1) by simp
    qed
    have "d0 \<noteq> 0"
    proof
      assume "d0 = 0"
      hence "d = (d \<bullet> b3) *\<^sub>R b3" by (simp add: d0_def)
      hence "d \<bullet> a2 = (d \<bullet> b3) * (b3 \<bullet> a2)" by (metis inner_scaleR_left)
      thus False using n52 cm(9)[THEN inner_zero_commute] by simp
    qed
    define x y where "x = c \<bullet> a4" and "y = (c \<bullet> a3) / (1 - g3\<^sup>2)"
    have g1: "1 - g3\<^sup>2 \<noteq> 0" using \<open>a3' \<noteq> 0\<close> unfolding a3n[symmetric] by simp
    define r where "r = c0 - x *\<^sub>R a4 - y *\<^sub>R a3'"
    have "r = 0"
    proof (rule six_orthogonal_vectors)
      let ?xs = "[b2, b3, b4, a3', a4, d0]"
      have nz: "u \<noteq> 0" if "u \<in> set ?xs" for u
        using that n1 \<open>a3' \<noteq> 0\<close> \<open>d0 \<noteq> 0\<close> by auto
      show "0 \<notin> set ?xs" using nz by blast
      show "sorted_wrt (\<lambda>u v. u \<bullet> v = 0) ?xs"
        unfolding a3'_def d0_def g3_def by (simp add: inner_simps cm' n1 inner_commute[of b4 a3] inner_commute[of b3 d])
      show "length ?xs = 6" by simp
      show "r \<bullet> u = 0" if "u \<in> set ?xs" for u
      proof -
        have "r \<bullet> b2 = 0" "r \<bullet> b3 = 0" "r \<bullet> b4 = 0" "r \<bullet> a4 = 0" "r \<bullet> d0 = 0" "r \<bullet> a3' = 0"
        proof -
          show "r \<bullet> b2 = 0" "r \<bullet> b3 = 0" "r \<bullet> b4 = 0" "r \<bullet> a4 = 0"
            unfolding r_def c0_def a3'_def x_def g3_def by (simp_all add: inner_simps cm' n1)
          have "c0 \<bullet> d0 = 0" unfolding c0_def d0_def using cb by (simp add: inner_simps cm' n1 inner_commute[of b3 d])
          thus "r \<bullet> d0 = 0" unfolding r_def d0_def a3'_def by (simp add: inner_simps cm')
          have "c0 \<bullet> a3' = c \<bullet> a3" unfolding c0_def a3'_def by (simp add: inner_simps cm')
          moreover have "a4 \<bullet> a3' = 0" unfolding a3'_def by (simp add: inner_simps cm')
          ultimately show "r \<bullet> a3' = 0" unfolding r_def using g1 by (simp add: inner_diff_left a3n y_def)
        qed
        thus ?thesis using that by auto
      qed
    qed
    hence c0: "c0 = x *\<^sub>R a4 + y *\<^sub>R a3'" by (simp add: r_def algebra_simps)
    show False
    proof (cases "c \<bullet> a3 = 0")
      case True
      hence "c0 = x *\<^sub>R a4" unfolding c0 y_def by simp
      hence "c0 \<bullet> a2 = x * (a4 \<bullet> a2)" by simp
      moreover have "c0 \<bullet> a2 = 0" unfolding c0_def by (simp add: inner_simps cm')
      ultimately show False using n42 n54 by (simp add: x_def)
    next
      case False
      have "c \<bullet> b3 = 0" by (rule P(1)[OF k5 k3 i53 False])
      hence c: "c = x *\<^sub>R a4 + y *\<^sub>R a3'" using c0 by (simp add: c0_def)
      define U3 U4 B4 where "U3 = ?f a3" and "U4 = ?f a4" and "B4 = ?f b4"
      have y0: "y \<noteq> 0" using False g1 by (simp add: y_def)
      have g3: "g3 = Re (U3 * cnj B4)" using p43(4) by (simp add: g3_def inner_commute U3_def B4_def mult.commute)
      define s where "s = Im (U3 * cnj B4)"
      have sq: "g3\<^sup>2 + s\<^sup>2 = 1" unfolding g3 s_def U3_def B4_def by (rule units_re_im[OF D(4)[OF k3] D(5)[OF k4]])
      have b: "B4 * cnj B4 = 1" "U4 * cnj U4 = 1" unfolding B4_def U4_def by (rule unit_product, rule D[OF k4])+
      have "U3 - of_real g3 * B4 = \<i> * of_real s * B4"
      proof -
        have "U3 = U3 * cnj B4 * B4" using b(1) by (simp add: mult.assoc mult.commute)
        also have "U3 * cnj B4 = of_real g3 + \<i> * of_real s" unfolding g3 s_def by (simp add: complex_eq_iff)
        finally show ?thesis by (simp add: algebra_simps)
      qed
      hence fc: "?f c = of_real x * U4 + \<i> * of_real (y * s) * B4"
        unfolding c a3'_def val_linear U3_def[symmetric] U4_def[symmetric] B4_def[symmetric] by (simp add: mult_ac)
      have "x\<^sup>2 + y\<^sup>2 * (1 - g3\<^sup>2) = 1"
      proof -
        have "c \<bullet> c = x\<^sup>2 * (a4 \<bullet> a4) + y\<^sup>2 * (a3' \<bullet> a3') + 2 * x * y * (a4 \<bullet> a3')"
          unfolding c by (simp add: inner_simps inner_commute[of a3' a4] power2_eq_square algebra_simps)
        moreover have "a4 \<bullet> a3' = 0" unfolding a3'_def by (simp add: inner_simps cm')
        ultimately show ?thesis unfolding n1 a3n by simp
      qed
      hence n: "x\<^sup>2 + (y * s)\<^sup>2 = 1" using sq by (simp add: power_mult_distrib) (metis add_diff_cancel_left')
      have "?f c * cnj (?f c) = 1" by (rule unit_product[OF D(4)[OF k5]])
      moreover have "?f c * cnj (?f c) = of_real (x\<^sup>2) * (U4 * cnj U4) + of_real ((y * s)\<^sup>2) * (B4 * cnj B4) + of_real (2 * (x * (y * s)) * Im (U4 * cnj B4))"
        unfolding fc by (simp add: complex_eq_iff power2_eq_square algebra_simps)
      ultimately have "complex_of_real (x\<^sup>2 + (y * s)\<^sup>2 + 2 * (x * (y * s)) * Im (U4 * cnj B4)) = of_real 1" unfolding b by simp
      hence "x * (y * s) * Im (U4 * cnj B4) = 0" using n unfolding of_real_eq_iff by simp
      moreover have "x \<noteq> 0" using n54 by (simp add: x_def)
      moreover have "s \<noteq> 0" using sq g1 by auto
      moreover have "Im (U4 * cnj B4) \<noteq> 0" unfolding U4_def B4_def by (rule D(6)[OF k4])
      ultimately show False using y0 by simp
    qed
  qed
qed

end

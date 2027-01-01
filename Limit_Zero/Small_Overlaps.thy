theory Small_Overlaps
  imports Phase_Systems
begin

section \<open>Limits with overlaps of size $o(\sqrt{|t|})$\<close>

text \<open>The index $\kappa(i)$ is a representative of the $k$ with $x_k\to e_i$. The phases are chosen such that
$\langle x_{\kappa(i)},x_k\rangle\ge0$ for these $k$.\<close>

definition aligned_limit :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<times> 'd) \<Rightarrow> bool" where
  "aligned_limit t x y X Y e a \<kappa> \<longleftrightarrow> zero_limit t x y X Y \<and> (\<forall>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<and> (\<forall>k. X k = e (a k)) \<and>
     (\<forall>i. a (\<kappa> i) = i) \<and> (\<forall>n k. \<exists>r\<ge>0. cinner (x n (\<kappa> (a k))) (x n k) = of_real r) \<and>
     (\<forall>j l. a j \<noteq> a l \<longrightarrow> half_small t (\<lambda>n. cinner (x n j) (x n l)))"

lemma basis_on_card:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on K y" shows "card K = CARD('d)"
proof -
  have s: "spectral K y (\<lambda>_. 1) = mat 1" by (rule equal_on_basis[OF K]) (simp add: spectral_on_basis[OF K])
  have "trace (spectral K y (\<lambda>_. 1)) = (\<Sum>k\<in>K. 1)"
    unfolding spectral_def trace_sum trace_mscale Finite_Test.trace_outer using K by (intro sum.cong refl) (simp add: basis_on_def)
  hence "trace (mat 1 :: complex ^ 'd ^ 'd) = (\<Sum>k\<in>K. 1)" unfolding s .
  moreover have "trace (mat 1 :: complex ^ 'd ^ 'd) = of_nat CARD('d)" by (simp add: trace_def mat_def)
  ultimately have "(of_nat CARD('d) :: complex) = of_nat (card K)" by simp
  thus ?thesis by (simp only: of_nat_eq_iff)
qed

lemma coordinates_not_constant:
  assumes K: "basis_on K y" and u: "\<And>k. k \<in> K \<Longrightarrow> cinner (y k) u = c" "c \<noteq> 0" and uv: "cinner v u = 0" and v: "cinner v v = 1"
  shows "\<exists>j0\<in>K. \<exists>j1\<in>K. cinner (y j0) v \<noteq> cinner (y j1) v"
proof (rule ccontr)
  assume h: "\<not> ?thesis"
  obtain k0 where k0: "k0 \<in> K" using nonempty_basis[OF K] by blast
  define b where "b = cinner (y k0) v"
  have ex: "(\<Sum>k\<in>K. cinner (y k) v *s y k) = v" for v using K unfolding basis_on_def by blast
  have "v = (\<Sum>k\<in>K. cinner (y k) v *s y k)" by (rule ex[symmetric])
  also have "\<dots> = (\<Sum>k\<in>K. (b / c) *s (cinner (y k) u *s y k))" 
  proof (intro sum.cong refl)
    fix k assume k: "k \<in> K"
    have "cinner (y k) v = b" unfolding b_def using h k k0 by blast
    thus "cinner (y k) v *s y k = (b / c) *s (cinner (y k) u *s y k)" unfolding u(1)[OF k] vec.scale_scale using u(2) by simp
  qed
  also have "\<dots> = (b / c) *s u" unfolding vec.scale_sum_right[symmetric] ex ..
  finally have "cinner v v = (b / c) * cinner v u" by (metis cinner_scale_right)
  thus False using uv v by simp
qed

lemma sqrt_near_one: "s \<ge> - 1 \<Longrightarrow> \<bar>sqrt (1 + s) - 1\<bar> \<le> \<bar>s\<bar>"
proof -
  assume s: "s \<ge> - 1"
  have "(sqrt (1 + s) - 1) * (sqrt (1 + s) + 1) = s" using s by (simp add: algebra_simps)
  hence "\<bar>s\<bar> = \<bar>sqrt (1 + s) - 1\<bar> * (sqrt (1 + s) + 1)" using s by (metis abs_mult abs_of_nonneg add_nonneg_nonneg real_sqrt_ge_zero zero_le_one add.commute diff_ge_0_iff_ge diff_minus_eq_add)
  moreover have "\<bar>sqrt (1 + s) - 1\<bar> * 1 \<le> \<bar>sqrt (1 + s) - 1\<bar> * (sqrt (1 + s) + 1)" using s by (intro mult_left_mono) simp_all
  ultimately show ?thesis by simp
qed

context
  fixes t :: "nat \<Rightarrow> real" and x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite" and X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd"
    and e :: "'d \<Rightarrow> complex ^ 'd" and a :: "'d \<times> 'd \<Rightarrow> 'd" and \<kappa> :: "'d \<Rightarrow> 'd \<times> 'd"
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and d: "2 \<le> CARD('d)"
begin

lemma Z: "zero_limit t x y X Y" and e_orth: "cinner (e i) (e p) = (if i = p then 1 else 0)" and X_eq: "X k = e (a k)" and a\<kappa>: "a (\<kappa> i) = i"
  and ref: "\<exists>r\<ge>0. cinner (x n (\<kappa> (a k))) (x n k) = of_real r" and overlap: "a j \<noteq> a l \<Longrightarrow> half_small t (\<lambda>n. cinner (x n j) (x n l))"
  using A unfolding aligned_limit_def by blast+

lemmas D = zero_limitD[OF Z]
lemmas rel = zero_limit_relations[OF Z d]
lemmas basis = limit_basis_facts[OF Z d e_orth X_eq]

lemma dt: "0 < real CARD('d) + t n" "(t n)\<^sup>2 \<noteq> 1"
  using parameter_bounds(1,2)[OF D(3,4)[of n]] d by simp_all

lemma x_lim: "(\<lambda>n. x n k) \<longlonglongrightarrow> e (a k)" using D(6)[of k] unfolding X_eq .
lemma ref_lim: "(\<lambda>n. x n (\<kappa> i)) \<longlonglongrightarrow> e i" using x_lim[of "\<kappa> i"] unfolding a\<kappa> .

lemma x_norm: "norm (x n k) = 1" and y_norm: "norm (y n k) = 1" using normal_norm_one[OF D(1)] by blast+

lemma overlap_le_one: "cmod (cinner (x n j) (x n l)) \<le> 1" using norm_cinner_le[of "x n j" "x n l"] by (simp add: x_norm)

lemma overlap_squares: "(\<Sum>m\<in>UNIV. (cmod (cinner (x n j) (x n m)))\<^sup>2) = real CARD('d)"
proof -
  have "complex_of_real (\<Sum>m\<in>UNIV. (cmod (cinner (x n j) (x n m)))\<^sup>2) = (\<Sum>m\<in>UNIV. cinner (x n j) (x n m) * cinner (x n m) (x n j))"
    unfolding of_real_sum cinner_mult_flip ..
  also have "\<dots> = of_real (real CARD('d))" unfolding frame_identity[OF D(1) dt(1)] normal_decompositionD(1)[OF D(1)] by simp
  finally show ?thesis by (simp only: of_real_eq_iff)
qed

lemma fibre_overlap_square:
  assumes jl: "a j = a l" shows "small t (\<lambda>n. 1 - (cmod (cinner (x n j) (x n l)))\<^sup>2)"
proof (rule small_le[where C = 1])
  let ?c = "\<lambda>n m. (cmod (cinner (x n j) (x n m)))\<^sup>2" and ?F = "fibre a (a j)"
  show "small t (\<lambda>n. \<Sum>m\<in>- ?F. ?c n m)"
    by (intro small_sum half_iff[THEN iffD1] overlap) (simp add: fibre_def)
  fix n
  have "(\<Sum>m\<in>UNIV. ?c n m) = (\<Sum>m\<in>?F. ?c n m) + (\<Sum>m\<in>- ?F. ?c n m)" by (simp add: sum.union_disjoint[symmetric] Un_commute)
  hence "(\<Sum>m\<in>- ?F. ?c n m) = (\<Sum>m\<in>?F. 1 - ?c n m)" unfolding overlap_squares sum_subtractf using basis_on_card[OF basis(1), of "a j"] by simp
  moreover have le: "0 \<le> 1 - ?c n m" for m using power_le_one[OF norm_ge_zero overlap_le_one, of n j m 2] by simp
  moreover have "1 - ?c n l \<le> (\<Sum>m\<in>?F. 1 - ?c n m)" by (rule member_le_sum) (use le jl in \<open>simp_all add: fibre_def\<close>)
  ultimately show "norm (1 - ?c n l) \<le> 1 * norm (\<Sum>m\<in>- ?F. ?c n m)" using le[of l] by simp
qed

lemma ref_distance: "half_small t (\<lambda>n. x n k - x n (\<kappa> (a k)))"
  unfolding half_iff
proof (rule small_le[OF fibre_overlap_square[of "\<kappa> (a k)" k], where C = 2])
  show "a (\<kappa> (a k)) = a k" by (rule a\<kappa>)
  fix n
  obtain r where r: "r \<ge> 0" "cinner (x n (\<kappa> (a k))) (x n k) = of_real r" using ref by blast
  have r1: "r \<le> 1" using overlap_le_one[of n "\<kappa> (a k)" k] r by simp
  have "complex_of_real ((norm (x n k - x n (\<kappa> (a k))))\<^sup>2) = of_real (2 - 2 * r)"
    unfolding cinner_self_norm[symmetric] cinner_diff normal_decompositionD(1)[OF D(1)] r(2) cinner_commute[of "x n k" "x n (\<kappa> (a k))"] by simp
  hence "(norm (x n k - x n (\<kappa> (a k))))\<^sup>2 = 2 - 2 * r" by (simp only: of_real_eq_iff)
  moreover have "r\<^sup>2 \<le> r" using mult_left_mono[OF r1 r(1)] by (simp add: power2_eq_square)
  ultimately show "norm ((norm (x n k - x n (\<kappa> (a k))))\<^sup>2) \<le> 2 * norm (1 - (cmod (cinner (x n (\<kappa> (a k))) (x n k)))\<^sup>2)"
    unfolding r(2) using r r1 by simp
qed

lemma fibre_distance: "a j = a l \<Longrightarrow> half_small t (\<lambda>n. x n j - x n l)"
  using half_diff[OF ref_distance[of j] ref_distance[of l]] by (simp add: algebra_simps)

lemma ref_overlap: "small t (\<lambda>n. cinner (x n (\<kappa> (a k))) (x n k) - 1)"
proof (rule small_le[OF fibre_overlap_square[of "\<kappa> (a k)" k], where C = 1])
  show "a (\<kappa> (a k)) = a k" by (rule a\<kappa>)
  fix n
  obtain r where r: "r \<ge> 0" "cinner (x n (\<kappa> (a k))) (x n k) = of_real r" using ref by blast
  have r1: "r \<le> 1" using overlap_le_one[of n "\<kappa> (a k)" k] r by simp
  have "r\<^sup>2 \<le> r" using mult_left_mono[OF r1 r(1)] by (simp add: power2_eq_square)
  moreover have "cmod (complex_of_real r - 1) = 1 - r" using r1 by (metis abs_minus_commute abs_of_nonneg diff_ge_0_iff_ge norm_of_real of_real_1 of_real_diff)
  ultimately show "norm (cinner (x n (\<kappa> (a k))) (x n k) - 1) \<le> 1 * norm (1 - (cmod (cinner (x n (\<kappa> (a k))) (x n k)))\<^sup>2)"
    unfolding r(2) using r r1 by simp
qed

lemma fibre_overlap:
  assumes jl: "a j = a l" shows "small t (\<lambda>n. cinner (x n j) (x n l) - 1)"
proof -
  let ?o = "\<lambda>n. x n (\<kappa> (a l))"
  have 1: "small t (\<lambda>n. cinner (x n j - ?o n) (x n l - ?o n))"
    by (rule small_half_product[OF fibre_distance fibre_distance norm_cinner_le]) (simp_all add: a\<kappa> jl)
  have "small t (\<lambda>n. cinner (x n j - ?o n) (x n l - ?o n) + (cinner (?o n) (x n l) - 1) + cnj (cinner (?o n) (x n j) - 1))"
    by (intro small_add 1 ref_overlap small_cnj) (use ref_overlap[of j] jl in simp)
  moreover have "cinner (x n j - ?o n) (x n l - ?o n) + (cinner (?o n) (x n l) - 1) + cnj (cinner (?o n) (x n j) - 1) = cinner (x n j) (x n l) - 1" for n
    unfolding cinner_diff normal_decompositionD(1)[OF D(1)] cinner_commute[of "x n j" "?o n"] by simp
  ultimately show ?thesis by simp
qed

lemma overlap_bounded: "(\<lambda>n. cinner (x n j) (x n l)) \<longlonglongrightarrow> cinner (e (a j)) (e (a l))" by (intro tendsto_cinner x_lim)

definition row_mean :: "'d \<Rightarrow> 'd \<times> 'd \<Rightarrow> nat \<Rightarrow> complex" where "row_mean p j n = (\<Sum>m\<in>fibre a p. cinner (x n j) (x n m)) / of_nat CARD('d)"
definition column_mean :: "'d \<Rightarrow> 'd \<times> 'd \<Rightarrow> nat \<Rightarrow> complex" where "column_mean i l n = (\<Sum>m\<in>fibre a i. cinner (x n m) (x n l)) / of_nat CARD('d)"

lemma two_fibres: "i \<noteq> p \<Longrightarrow> (\<Sum>m\<in>UNIV. if a m = i then f m else if a m = p then g m else 0) = (\<Sum>m\<in>fibre a i. f m) + (\<Sum>m\<in>fibre a p. g m)"
  for f g :: "'d \<times> 'd \<Rightarrow> 'b::comm_monoid_add"
proof -
  assume ip: "i \<noteq> p"
  have "(\<Sum>m\<in>UNIV. if a m = i then f m else if a m = p then g m else 0) = (\<Sum>m\<in>UNIV. (if m \<in> fibre a i then f m else 0) + (if m \<in> fibre a p then g m else 0))"
    by (intro sum.cong refl) (use ip in \<open>auto simp: fibre_def\<close>)
  thus ?thesis by (simp add: sum.distrib sum.If_cases)
qed

lemma overlap_split:
  assumes j: "a j = i" and l: "a l = p" and ip: "i \<noteq> p"
  shows "small t (\<lambda>n. cinner (x n j) (x n l) - row_mean p j n - column_mean i l n)"
proof -
  let ?T = "\<lambda>m n. cinner (x n j) (x n m) * cinner (x n m) (x n l)"
  let ?c = "\<lambda>m n. if a m = i then cinner (x n m) (x n l) else if a m = p then cinner (x n j) (x n m) else 0"
  have "small t (\<lambda>n. ?T m n - ?c m n)" for m
  proof -
    consider "a m = i" | "a m = p" "a m \<noteq> i" | "a m \<noteq> i" "a m \<noteq> p" by blast
    thus ?thesis
    proof cases
      case 1
      have "small t (\<lambda>n. (cinner (x n j) (x n m) - 1) * cinner (x n m) (x n l))" by (rule small_mult(1)[OF fibre_overlap overlap_bounded]) (simp add: 1 j)
      thus ?thesis using 1 by (simp add: algebra_simps)
    next
      case 2
      have "small t (\<lambda>n. cinner (x n j) (x n m) * (cinner (x n m) (x n l) - 1))" by (rule small_mult(2)[OF fibre_overlap overlap_bounded]) (simp add: 2 l)
      thus ?thesis using 2 by (simp add: algebra_simps)
    next
      case 3
      have "small t (?T m)" by (intro half_mult overlap) (use 3 j l in auto)
      thus ?thesis using 3 by simp
    qed
  qed
  hence "small t (\<lambda>n. \<Sum>m\<in>UNIV. ?T m n - ?c m n)" by (intro small_sum)
  moreover have "(\<Sum>m\<in>UNIV. ?T m n - ?c m n) = of_nat CARD('d) * (cinner (x n j) (x n l) - row_mean p j n - column_mean i l n)" for n
    unfolding sum_subtractf frame_identity[OF D(1) dt(1)] two_fibres[OF ip] row_mean_def column_mean_def by (simp add: field_simps)
  ultimately have "small t (\<lambda>n. of_nat CARD('d) * (cinner (x n j) (x n l) - row_mean p j n - column_mean i l n))" by (simp only:)
  from small_mult(2)[OF this tendsto_const[of "1 / of_nat CARD('d)"]] show ?thesis by simp
qed

definition first_phase :: "'d \<Rightarrow> 'd \<times> 'd \<Rightarrow> nat \<Rightarrow> complex" where "first_phase p j n = of_real (sqrt (real CARD('d) + t n)) * cinner (y n j) (x n (\<kappa> p))"
definition second_phase :: "'d \<Rightarrow> 'd \<times> 'd \<Rightarrow> nat \<Rightarrow> complex" where "second_phase i l n = of_real (sqrt (real CARD('d) + t n)) * cinner (x n (\<kappa> i)) (y n l)"

lemma root_square: "complex_of_real (sqrt (real CARD('d) + t n)) * of_real (sqrt (real CARD('d) + t n)) = of_real (real CARD('d) + t n)"
  unfolding of_real_mult[symmetric] using dt(1)[of n] by simp

lemma root_lim: "(\<lambda>n. complex_of_real (sqrt (real CARD('d) + t n))) \<longlonglongrightarrow> of_real (sqrt CARD('d))"
  using tendsto_of_real[OF tendsto_real_sqrt[OF tendsto_add[OF tendsto_const[of "real CARD('d)"] D(5)]], where 'a = complex] by simp

lemma first_phase_lim: "first_phase p j \<longlonglongrightarrow> of_real (sqrt CARD('d)) * cinner (Y j) (e p)" unfolding first_phase_def by (intro tendsto_mult root_lim tendsto_cinner D ref_lim)
lemma second_phase_lim: "second_phase i l \<longlonglongrightarrow> of_real (sqrt CARD('d)) * cinner (e i) (Y l)" unfolding second_phase_def by (intro tendsto_mult root_lim tendsto_cinner D ref_lim)

lemma phases_unit:
  shows "a j \<noteq> p \<Longrightarrow> cnj (first_phase p j n) * first_phase p j n = 1" "a l \<noteq> i \<Longrightarrow> cnj (second_phase i l n) * second_phase i l n = 1"
proof -
  have c: "cnj (of_real (sqrt (real CARD('d) + t n)) * z) * (of_real (sqrt (real CARD('d) + t n)) * z) = 1" if "(cmod z)\<^sup>2 = 1 / (real CARD('d) + t n)" for z
  proof -
    have "cnj (of_real (sqrt (real CARD('d) + t n)) * z) * (of_real (sqrt (real CARD('d) + t n)) * z) = (of_real (sqrt (real CARD('d) + t n)) * of_real (sqrt (real CARD('d) + t n))) * (z * cnj z)" by simp
    also have "\<dots> = of_real ((real CARD('d) + t n) * (1 / (real CARD('d) + t n)))" unfolding root_square complex_norm_square[symmetric] that of_real_mult ..
    finally show ?thesis using dt(1)[of n] by simp
  qed
  show "a j \<noteq> p \<Longrightarrow> cnj (first_phase p j n) * first_phase p j n = 1" unfolding first_phase_def
    by (rule c[OF normal_relations(2)[OF D(1,2) dt(2,1)]]) (use a\<kappa> in auto)
  show "a l \<noteq> i \<Longrightarrow> cnj (second_phase i l n) * second_phase i l n = 1" unfolding second_phase_def
    by (rule c[OF normal_relations(3)[OF D(1,2) dt(2,1)]]) (use a\<kappa> in auto)
qed

lemma overlap_direction:
  assumes j: "a j = i" and l: "a l = p" and ip: "i \<noteq> p"
  shows "small t (\<lambda>n. cinner (x n j) (x n l) - cnj (cinner (x n j) (x n l)) * (first_phase p j n * second_phase i l n))"
proof -
  let ?a = "\<lambda>n. cinner (x n j) (x n l)" and ?D = "\<lambda>n. complex_of_real (real CARD('d) + t n)" and ?C = "\<lambda>n. cinner (x n j) (y n l) * cinner (y n j) (x n l)"
  have jl: "j \<noteq> l" using assms by blast
  have ex: "?a n = cnj (?a n) * (?D n * ?C n)" for n
  proof (cases "?a n = 0")
    case False
    obtain \<rho> where \<rho>: "\<rho> > 0" "(?a n)\<^sup>2 = of_real \<rho> * ?C n" using equiangular_tight_frame(4)[OF D(1-4) d jl] by blast
    have c: "(cmod (?C n)) * (real CARD('d) + t n) = 1"
    proof -
      have "(cmod (?C n))\<^sup>2 = (1 / (real CARD('d) + t n))\<^sup>2"
        unfolding norm_mult power_mult_distrib normal_relations(2,3)[OF D(1,2) dt(2,1) jl] by (simp add: power2_eq_square)
      hence "cmod (?C n) = 1 / (real CARD('d) + t n)" using dt(1)[of n] by (simp add: power2_eq_iff_nonneg)
      thus ?thesis using dt(1)[of n] by simp
    qed
    have "(cmod (?a n))\<^sup>2 = \<rho> * cmod (?C n)" using arg_cong[OF \<rho>(2), of cmod] \<rho>(1) by (simp add: norm_mult norm_power)
    hence r: "\<rho> = (cmod (?a n))\<^sup>2 * (real CARD('d) + t n)" using c by (simp add: mult.assoc)
    have "?a n * ?a n = ?a n * (cnj (?a n) * (?D n * ?C n))"
      using \<rho>(2) unfolding r of_real_mult complex_norm_square by (simp add: power2_eq_square mult_ac)
    thus ?thesis using False mult_left_cancel by blast
  qed simp
  let ?u = "\<lambda>n. x n j - x n (\<kappa> i)" and ?v = "\<lambda>n. x n l - x n (\<kappa> p)"
  have hu: "half_small t ?u" "half_small t ?v" by (intro fibre_distance, simp add: a\<kappa> j l)+
  have ha: "half_small t (\<lambda>n. cnj (?a n))" by (intro half_cnj overlap) (use assms in simp)
  have Dl: "?D \<longlonglongrightarrow> of_real (real CARD('d) + 0)" by (intro tendsto_of_real tendsto_add tendsto_const D)
  have h1: "half_small t (\<lambda>n. cinner (?u n) (y n l))" using half_cinner[OF hu(1) D(7)[of l]] unfolding half_small_def cmod_cinner_commute[of "y _ l"] .
  have h2: "half_small t (\<lambda>n. cinner (y n j) (?v n))" by (rule half_cinner[OF hu(2) D(7)])
  have "small t (\<lambda>n. cnj (?a n) * (cinner (?u n) (y n l)) * (?D n * cinner (y n j) (x n l)) + cnj (?a n) * (cinner (y n j) (?v n)) * (?D n * cinner (x n (\<kappa> i)) (y n l)))"
    by (intro small_add small_mult(1)[OF half_mult[OF ha h1] tendsto_mult[OF Dl tendsto_cinner[OF D(7) D(6)]]]
        small_mult(1)[OF half_mult[OF ha h2] tendsto_mult[OF Dl tendsto_cinner[OF D(6) D(7)]]])
  moreover have "cnj (?a n) * (cinner (?u n) (y n l)) * (?D n * cinner (y n j) (x n l)) + cnj (?a n) * (cinner (y n j) (?v n)) * (?D n * cinner (x n (\<kappa> i)) (y n l))
      = ?a n - cnj (?a n) * (first_phase p j n * second_phase i l n)" for n
  proof -
    have w: "first_phase p j n * second_phase i l n = ?D n * (cinner (x n (\<kappa> i)) (y n l) * cinner (y n j) (x n (\<kappa> p)))"
      unfolding first_phase_def second_phase_def root_square[symmetric] by (simp only: mult_ac)
    have "?a n - cnj (?a n) * (first_phase p j n * second_phase i l n) = cnj (?a n) * (?D n * ?C n) - cnj (?a n) * (first_phase p j n * second_phase i l n)" by (subst (1) ex) (rule refl)
    thus ?thesis unfolding w cinner_diff by (simp add: algebra_simps)
  qed
  ultimately show ?thesis by (simp only:)
qed

lemma phases_not_constant:
  assumes ip: "i \<noteq> p"
  shows "\<exists>j0\<in>fibre a i. \<exists>j1\<in>fibre a i. complex_of_real (sqrt CARD('d)) * cinner (Y j0) (e p) \<noteq> of_real (sqrt CARD('d)) * cinner (Y j1) (e p)"
    "\<exists>l0\<in>fibre a p. \<exists>l1\<in>fibre a p. complex_of_real (sqrt CARD('d)) * cinner (e i) (Y l0) \<noteq> of_real (sqrt CARD('d)) * cinner (e i) (Y l1)"
proof -
  have yx: "cinner (Y k) (e q) = of_real (1 / sqrt CARD('d))" if "k \<in> fibre a q" for k q using rel(3)[of k] that by (simp add: X_eq fibre_def)
  have s: "complex_of_real (1 / sqrt CARD('d)) \<noteq> 0" "complex_of_real (sqrt CARD('d)) \<noteq> 0" by simp_all
  show "\<exists>j0\<in>fibre a i. \<exists>j1\<in>fibre a i. complex_of_real (sqrt CARD('d)) * cinner (Y j0) (e p) \<noteq> of_real (sqrt CARD('d)) * cinner (Y j1) (e p)"
    using coordinates_not_constant[where K = "fibre a i" and y = Y and u = "e i" and v = "e p", OF basis(1) yx s(1)] ip s(2) by (simp add: e_orth)
  have "\<exists>l0\<in>fibre a p. \<exists>l1\<in>fibre a p. cinner (Y l0) (e i) \<noteq> cinner (Y l1) (e i)"
    using coordinates_not_constant[where K = "fibre a p" and y = Y and u = "e p" and v = "e i", OF basis(1) yx s(1)] ip by (simp add: e_orth)
  thus "\<exists>l0\<in>fibre a p. \<exists>l1\<in>fibre a p. complex_of_real (sqrt CARD('d)) * cinner (e i) (Y l0) \<noteq> of_real (sqrt CARD('d)) * cinner (e i) (Y l1)"
    using s(2) unfolding cinner_commute[of "e i"] by (metis complex_cnj_cnj mult_left_cancel)
qed

lemma row_col_half:
  assumes ip: "i \<noteq> p" shows "a j = i \<Longrightarrow> half_small t (row_mean p j)" "a l = p \<Longrightarrow> half_small t (column_mean i l)"
  unfolding row_mean_def column_mean_def divide_inverse mult.commute[of _ "inverse _"]
  by (intro half_bounded_mult[OF _ tendsto_const] half_sum overlap; use ip in \<open>simp add: fibre_def\<close>)+

theorem overlap_form:
  assumes ip: "i \<noteq> p"
  shows "\<exists>\<mu> \<nu>. half_small t \<mu> \<and> half_small t \<nu> \<and> (\<forall>j\<in>fibre a i. small t (\<lambda>n. row_mean p j n - \<mu> n * first_phase p j n - \<nu> n)) \<and>
    (\<forall>l\<in>fibre a p. small t (\<lambda>n. column_mean i l n - cnj (\<mu> n) * second_phase i l n + \<nu> n))"
proof -
  obtain j0 j1 where j: "j0 \<in> fibre a i" "j1 \<in> fibre a i" "complex_of_real (sqrt CARD('d)) * cinner (Y j0) (e p) \<noteq> of_real (sqrt CARD('d)) * cinner (Y j1) (e p)"
    using phases_not_constant(1)[OF ip] by blast
  obtain l0 l1 where l: "l0 \<in> fibre a p" "l1 \<in> fibre a p" "complex_of_real (sqrt CARD('d)) * cinner (e i) (Y l0) \<noteq> of_real (sqrt CARD('d)) * cinner (e i) (Y l1)"
    using phases_not_constant(2)[OF ip] by blast
  show ?thesis
  proof (rule phase_system[where J = "fibre a i" and L = "fibre a p" and \<omega> = "first_phase p" and \<eta> = "second_phase i" and g = "row_mean p" and r = "column_mean i", OF _ first_phase_lim second_phase_lim _ _ _ _ j l])
    fix j l assume "j \<in> fibre a i" "l \<in> fibre a p"
    hence jl: "a j = i" "a l = p" by (simp_all add: fibre_def)
    let ?a = "\<lambda>n. cinner (x n j) (x n l)" and ?w = "\<lambda>n. first_phase p j n * second_phase i l n"
    have w: "?w \<longlonglongrightarrow> (of_real (sqrt CARD('d)) * cinner (Y j) (e p)) * (of_real (sqrt CARD('d)) * cinner (e i) (Y l))" by (intro tendsto_mult first_phase_lim second_phase_lim)
    note s = overlap_split[OF jl ip]
    have "small t (\<lambda>n. (?a n - cnj (?a n) * ?w n) - (?a n - row_mean p j n - column_mean i l n) + cnj (?a n - row_mean p j n - column_mean i l n) * ?w n)"
      by (intro small_add small_diff overlap_direction jl ip s small_mult(1)[OF small_cnj[OF s] w])
    thus "small t (\<lambda>n. (row_mean p j n + column_mean i l n) - cnj (row_mean p j n + column_mean i l n) * ?w n)" by (simp add: algebra_simps)
  qed (use ip row_col_half phases_unit in \<open>auto simp: fibre_def\<close>)
qed

end

end

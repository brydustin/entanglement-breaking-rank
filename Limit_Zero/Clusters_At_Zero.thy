theory Clusters_At_Zero
  imports Limits_At_Zero Diagonal_Algebras
begin

section \<open>Contractions of the decomposition identity\<close>

lemma decomposition_vector:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y"
  shows "of_real (real CARD('d) + t) *s (\<Sum>m\<in>UNIV. (cinner u (x m) * cinner (x m) v * cinner (y m) w) *s y m)
      = of_real CARD('d) *s (cinner u v *s w + (of_real t * cinner u w) *s v)"
proof -
  let ?D = "complex_of_real (real CARD('d) + t)" and ?c = "complex_of_real (real CARD('d))" and ?t = "complex_of_real t"
  have 1: "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))
      = ?c * (cnj (u $ c) * (if b = e then 1 else 0) + ?t * cnj (u $ e) * (if b = c then 1 else 0))" for b c e
  proof -
    have "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))
        = (\<Sum>a\<in>UNIV. cnj (u $ a) * (?D * (\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))))"
      unfolding cinner_def sum_distrib_left sum_distrib_right by (subst sum.swap) (intro sum.cong refl, simp add: mult_ac)
    also have "\<dots> = (\<Sum>a\<in>UNIV. cnj (u $ a) * (?c * ((if a = c \<and> b = e then 1 else 0) + ?t * (if a = e \<and> b = c then 1 else 0))))"
      unfolding normal_decompositionD(5)[OF N] ..
    also have "\<dots> = ?c * ((\<Sum>a\<in>UNIV. if a = c then cnj (u $ c) * (if b = e then 1 else 0) else 0) + (\<Sum>a\<in>UNIV. if a = e then ?t * cnj (u $ e) * (if b = c then 1 else 0) else 0))"
      unfolding sum.distrib[symmetric] sum_distrib_left by (intro sum.cong refl) (simp add: algebra_simps)
    finally show ?thesis by simp
  qed
  have 2: "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v * (y m $ b * cnj (y m $ e)))
      = ?c * (cinner u v * (if b = e then 1 else 0) + ?t * cnj (u $ e) * v $ b)" for b e
  proof -
    have "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v * (y m $ b * cnj (y m $ e)))
        = (\<Sum>c\<in>UNIV. v $ c * (?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))))"
      unfolding cinner_def[of "x _" v] sum_distrib_left sum_distrib_right by (subst sum.swap) (intro sum.cong refl, simp add: mult_ac)
    also have "\<dots> = ?c * ((\<Sum>c\<in>UNIV. cnj (u $ c) * v $ c) * (if b = e then 1 else 0) + (\<Sum>c\<in>UNIV. if c = b then ?t * cnj (u $ e) * v $ b else 0))"
      unfolding 1 unfolding distrib_left sum_distrib_left sum_distrib_right sum.distrib[symmetric] by (intro sum.cong refl) (simp add: mult_ac)
    finally show ?thesis by (simp add: cinner_def)
  qed
  have "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v * cinner (y m) w * y m $ b) = ?c * (cinner u v * w $ b + ?t * cinner u w * v $ b)" for b
  proof -
    have "?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v * cinner (y m) w * y m $ b)
        = (\<Sum>e\<in>UNIV. w $ e * (?D * (\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v * (y m $ b * cnj (y m $ e)))))"
      unfolding cinner_def[of "y _" w] sum_distrib_left sum_distrib_right by (subst sum.swap) (intro sum.cong refl, simp add: mult_ac)
    also have "\<dots> = ?c * ((\<Sum>e\<in>UNIV. if e = b then cinner u v * w $ b else 0) + ?t * (\<Sum>e\<in>UNIV. cnj (u $ e) * w $ e) * v $ b)"
      unfolding 2 unfolding distrib_left sum_distrib_left sum_distrib_right sum.distrib[symmetric] by (intro sum.cong refl) (simp add: mult_ac)
    finally show ?thesis by (simp add: cinner_def[of u w])
  qed
  thus ?thesis by (simp add: vec_eq_iff algebra_simps)
qed

lemma frame_identity:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0"
  shows "(\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v) = of_nat CARD('d) * cinner u v"
proof -
  have "(\<Sum>m\<in>UNIV. cinner u (x m) * cinner (x m) v) = (\<Sum>m\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>k\<in>UNIV. cnj (u $ i) * v $ k * (x m $ i * cnj (x m $ k)))"
    unfolding cinner_def sum_product by (intro sum.cong refl) (simp add: mult_ac)
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>k\<in>UNIV. cnj (u $ i) * v $ k * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k)))"
    unfolding sum_distrib_left by (subst sum.swap) (intro sum.cong refl, rule sum.swap)
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>k\<in>UNIV. if i = k then of_nat CARD('d) * (cnj (u $ i) * v $ i) else 0)"
    unfolding sum_x_x[OF N dt] by (intro sum.cong refl) simp
  finally show ?thesis by (simp add: cinner_def sum_distrib_left)
qed

lemma zero_limit_phases:
  assumes Z: "zero_limit t x y X Y" and c: "\<And>k. cmod (c k) = 1"
  shows "zero_limit t (\<lambda>n k. c k *s x n k) (\<lambda>n k. c k *s y n k) (\<lambda>k. c k *s X k) (\<lambda>k. c k *s Y k)"
  using zero_limitD[OF Z] normal_decomposition_phases[OF zero_limitD(1)[OF Z] c] unfolding zero_limit_def by (simp add: tendsto_scale_vector)

lemma zero_limit_swap: "zero_limit t x y X Y \<Longrightarrow> zero_limit t y x Y X"
  unfolding zero_limit_def using normal_decomposition_swap by blast

lemma zero_limit_subsequence:
  assumes Z: "zero_limit t x y X Y" and r: "strict_mono r"
  shows "zero_limit (\<lambda>n. t (r n)) (\<lambda>n. x (r n)) (\<lambda>n. y (r n)) X Y"
proof -
  note D = zero_limitD[OF Z] and S = subsequence_limit[OF _ r]
  show ?thesis unfolding zero_limit_def using D(1-4) S[OF D(5)] S[OF D(6)] S[OF D(7)] by blast
qed

lemma zero_limit_vector:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y"
  shows "(\<Sum>m\<in>UNIV. (cinner u (X m) * cinner (X m) v * cinner (Y m) w) *s Y m) = cinner u v *s w"
proof -
  note D = zero_limitD[OF Z]
  let ?c = "complex_of_real (real CARD('d))"
  have "(\<lambda>n. of_real (real CARD('d) + t n) *s (\<Sum>m\<in>UNIV. (cinner u (x n m) * cinner (x n m) v * cinner (y n m) w) *s y n m))
      \<longlonglongrightarrow> of_real (real CARD('d) + 0) *s (\<Sum>m\<in>UNIV. (cinner u (X m) * cinner (X m) v * cinner (Y m) w) *s Y m)"
    by (intro tendsto_scale_vector tendsto_sum tendsto_mult tendsto_of_real tendsto_add tendsto_const tendsto_cinner D)
  moreover have "(\<lambda>n. ?c *s (cinner u v *s w + (of_real (t n) * cinner u w) *s v)) \<longlonglongrightarrow> ?c *s (cinner u v *s w + (of_real 0 * cinner u w) *s v)"
    by (intro tendsto_scale_vector tendsto_mult tendsto_of_real tendsto_add tendsto_const D)
  ultimately have "?c *s (\<Sum>m\<in>UNIV. (cinner u (X m) * cinner (X m) v * cinner (Y m) w) *s Y m) = ?c *s (cinner u v *s w)"
    unfolding decomposition_vector[OF D(1)] using LIMSEQ_unique by fastforce
  thus ?thesis by (simp only: vector_mul_lcancel) simp
qed

section \<open>Two clusters\<close>

text \<open>Let $x_k\to e$ for $k\in K$ and $x_k\to e'$ for $k\in K'$, and let all products $a_{jk}a_{kl}$ with $k\notin K\cup K'$ be
$o(s)$. Then the limits of $a_{jl}/s$ have the form $G_j+R_l$.\<close>

theorem two_clusters:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and s :: "nat \<Rightarrow> real"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)"
    and K: "basis_on K Y" "\<And>k. k \<in> K \<Longrightarrow> X k = e" and K': "basis_on K' Y" "\<And>k. k \<in> K' \<Longrightarrow> X k = e'" and KK: "K \<inter> K' = {}"
    and e: "cinner e e = 1" "cinner e' e' = 1" and th: "(\<lambda>n. complex_of_real (t n / s n)) \<longlonglongrightarrow> \<theta>"
    and al: "\<And>j l. j \<in> K \<Longrightarrow> l \<in> K' \<Longrightarrow> (\<lambda>n. cinner (x n j) (x n l) / of_real (s n)) \<longlonglongrightarrow> \<alpha> j l"
    and cross: "\<And>j l k. j \<in> K \<Longrightarrow> l \<in> K' \<Longrightarrow> k \<notin> K \<Longrightarrow> k \<notin> K' \<Longrightarrow> (\<lambda>n. cinner (x n j) (x n k) * cinner (x n k) (x n l) / of_real (s n)) \<longlonglongrightarrow> 0"
  shows "\<exists>G R. (\<forall>j\<in>K. \<forall>l\<in>K'. \<alpha> j l = G j + R l) \<and>
    (\<forall>w. spectral K Y (\<lambda>k. cnj (G k)) *v w + spectral K' Y (\<lambda>k. cnj (R k)) *v w = (\<theta> * cinner e' w) *s e)"
proof -
  note D = zero_limitD[OF Z]
  let ?d = "complex_of_real (real CARD('d))"
  have d0: "?d \<noteq> 0" by simp
  have fK: "finite K" "finite K'" using K(1) K'(1) unfolding basis_on_def by blast+
  have ne: "L \<noteq> {}" if "basis_on L Y" for L :: "('d \<times> 'd) set"
  proof
    assume "L = {}"
    hence "axis undefined 1 = (0 :: complex ^ 'd)" using that unfolding basis_on_def by (metis sum.empty)
    thus False by (simp add: axis_eq_0_iff)
  qed
  define c where "c j l m = (if m \<in> K then \<alpha> m l else if m \<in> K' then \<alpha> j m else 0)" for j l m
  define p where "p j l m n = cinner (x n j) (x n m) * cinner (x n m) (x n l) / of_real (s n)" for j l m n
  have pf: "p j l m = (\<lambda>n. cinner (x n j) (x n m) * cinner (x n m) (x n l) / of_real (s n))" for j l m by (simp add: p_def fun_eq_iff)
  have split: "(\<Sum>m\<in>UNIV. h m) = (\<Sum>m\<in>K. h m) + (\<Sum>m\<in>K'. h m)" if "\<And>m. m \<notin> K \<Longrightarrow> m \<notin> K' \<Longrightarrow> h m = 0" for h :: "'d \<times> 'd \<Rightarrow> 'b::comm_monoid_add"
  proof -
    have "(\<Sum>m\<in>UNIV. h m) = (\<Sum>m\<in>K \<union> K'. h m)" by (rule sum.mono_neutral_right) (use that in auto)
    thus ?thesis unfolding sum.union_disjoint[OF fK KK] .
  qed
  have pl: "p j l m \<longlonglongrightarrow> c j l m" if jl: "j \<in> K" "l \<in> K'" for j l m
  proof -
    consider "m \<in> K" | "m \<in> K'" "m \<notin> K" | "m \<notin> K" "m \<notin> K'" by blast
    thus ?thesis
    proof cases
      case 1
      have "(\<lambda>n. cinner (x n j) (x n m) * (cinner (x n m) (x n l) / of_real (s n))) \<longlonglongrightarrow> cinner (X j) (X m) * \<alpha> m l"
        by (intro tendsto_mult tendsto_cinner D al 1 jl)
      thus ?thesis using 1 jl by (simp add: pf c_def K e)
    next
      case 2
      have "(\<lambda>n. (cinner (x n j) (x n m) / of_real (s n)) * cinner (x n m) (x n l)) \<longlonglongrightarrow> \<alpha> j m * cinner (X m) (X l)"
        by (intro tendsto_mult tendsto_cinner D al 2 jl)
      thus ?thesis using 2 jl by (simp add: pf c_def K' e)
    next
      case 3 thus ?thesis using cross[OF jl 3] by (simp add: pf c_def)
    qed
  qed
  have sum: "(\<Sum>m\<in>K. \<alpha> m l) + (\<Sum>m\<in>K'. \<alpha> j m) = ?d * \<alpha> j l" if jl: "j \<in> K" "l \<in> K'" for j l
  proof -
    have "(\<lambda>n. \<Sum>m\<in>UNIV. p j l m n) \<longlonglongrightarrow> (\<Sum>m\<in>UNIV. c j l m)" by (intro tendsto_sum pl jl)
    moreover have "(\<Sum>m\<in>UNIV. p j l m n) = ?d * (cinner (x n j) (x n l) / of_real (s n))" for n
    proof -
      have "0 < real CARD('d) + t n" by (rule parameter_bounds(1)[OF D(3,4)]) (use d in simp)
      from frame_identity[OF D(1) this] show ?thesis unfolding p_def sum_divide_distrib[symmetric] by simp
    qed
    moreover have "(\<lambda>n. ?d * (cinner (x n j) (x n l) / of_real (s n))) \<longlonglongrightarrow> ?d * \<alpha> j l" by (intro tendsto_mult tendsto_const al jl)
    ultimately have "(\<Sum>m\<in>UNIV. c j l m) = ?d * \<alpha> j l" using LIMSEQ_unique by simp
    moreover have "(\<Sum>m\<in>UNIV. c j l m) = (\<Sum>m\<in>K. c j l m) + (\<Sum>m\<in>K'. c j l m)" by (rule split) (simp add: c_def)
    moreover have "(\<Sum>m\<in>K. c j l m) = (\<Sum>m\<in>K. \<alpha> m l)" by (intro sum.cong) (simp_all add: c_def)
    moreover have "(\<Sum>m\<in>K'. c j l m) = (\<Sum>m\<in>K'. \<alpha> j m)" by (intro sum.cong) (use KK in \<open>auto simp: c_def\<close>)
    ultimately show ?thesis by simp
  qed
  have vec: "(\<Sum>m\<in>K. (cnj (\<alpha> m l) * cinner (Y m) w) *s Y m) + (\<Sum>m\<in>K'. (cnj (\<alpha> j m) * cinner (Y m) w) *s Y m)
      = cnj (\<alpha> j l) *s w + (\<theta> * cinner e' w) *s e" if jl: "j \<in> K" "l \<in> K'" for j l w
  proof -
    have cp: "cinner (x n l) (x n m) * cinner (x n m) (x n j) = cnj (p j l m n) * of_real (s n)" if "s n \<noteq> 0" for m n
      unfolding p_def using that by (simp add: cinner_commute[of "x n l"] cinner_commute[of "x n m" "x n j"] mult.commute)
    have eq: "of_real (real CARD('d) + t n) *s (\<Sum>m\<in>UNIV. (cnj (p j l m n) * cinner (y n m) w) *s y n m)
        = ?d *s (cnj (cinner (x n j) (x n l) / of_real (s n)) *s w + (of_real (t n / s n) * cinner (x n l) w) *s x n j)" for n
    proof (cases "s n = 0")
      case False
      have "of_real (s n) *s (of_real (real CARD('d) + t n) *s (\<Sum>m\<in>UNIV. (cnj (p j l m n) * cinner (y n m) w) *s y n m))
          = of_real (real CARD('d) + t n) *s (\<Sum>m\<in>UNIV. (cinner (x n l) (x n m) * cinner (x n m) (x n j) * cinner (y n m) w) *s y n m)"
        unfolding cp[OF False] by (simp add: vec.scale_sum_right vec.scale_scale mult_ac)
      also have "\<dots> = of_real (s n) *s (?d *s (cnj (cinner (x n j) (x n l) / of_real (s n)) *s w + (of_real (t n / s n) * cinner (x n l) w) *s x n j))"
        unfolding decomposition_vector[OF D(1)] using False by (simp add: cinner_commute[of "x n l" "x n j"] vec.scale_right_distrib vec.scale_scale)
      finally show ?thesis using False by (simp only: vector_mul_lcancel) simp
    qed (simp add: p_def)
    have "(\<lambda>n. of_real (real CARD('d) + t n) *s (\<Sum>m\<in>UNIV. (cnj (p j l m n) * cinner (y n m) w) *s y n m))
        \<longlonglongrightarrow> of_real (real CARD('d) + 0) *s (\<Sum>m\<in>UNIV. (cnj (c j l m) * cinner (Y m) w) *s Y m)"
      by (intro tendsto_scale_vector tendsto_sum tendsto_mult tendsto_cnj tendsto_of_real tendsto_add tendsto_const tendsto_cinner D pl jl)
    moreover have "(\<lambda>n. ?d *s (cnj (cinner (x n j) (x n l) / of_real (s n)) *s w + (of_real (t n / s n) * cinner (x n l) w) *s x n j))
        \<longlonglongrightarrow> ?d *s (cnj (\<alpha> j l) *s w + (\<theta> * cinner (X l) w) *s X j)"
      by (intro tendsto_scale_vector tendsto_mult tendsto_cnj tendsto_add tendsto_const tendsto_cinner D th al jl)
    ultimately have "of_real (real CARD('d) + 0) *s (\<Sum>m\<in>UNIV. (cnj (c j l m) * cinner (Y m) w) *s Y m) = ?d *s (cnj (\<alpha> j l) *s w + (\<theta> * cinner (X l) w) *s X j)"
      unfolding eq by (rule LIMSEQ_unique)
    hence "(\<Sum>m\<in>UNIV. (cnj (c j l m) * cinner (Y m) w) *s Y m) = cnj (\<alpha> j l) *s w + (\<theta> * cinner e' w) *s e"
      unfolding K(2)[OF jl(1)] K'(2)[OF jl(2)] by (simp only: add_0_right vector_mul_lcancel) simp
    moreover have "(\<Sum>m\<in>UNIV. (cnj (c j l m) * cinner (Y m) w) *s Y m) = (\<Sum>m\<in>K. (cnj (c j l m) * cinner (Y m) w) *s Y m) + (\<Sum>m\<in>K'. (cnj (c j l m) * cinner (Y m) w) *s Y m)"
      by (rule split) (simp add: c_def)
    moreover have "(\<Sum>m\<in>K. (cnj (c j l m) * cinner (Y m) w) *s Y m) = (\<Sum>m\<in>K. (cnj (\<alpha> m l) * cinner (Y m) w) *s Y m)" by (intro sum.cong) (simp_all add: c_def)
    moreover have "(\<Sum>m\<in>K'. (cnj (c j l m) * cinner (Y m) w) *s Y m) = (\<Sum>m\<in>K'. (cnj (\<alpha> j m) * cinner (Y m) w) *s Y m)" by (intro sum.cong) (use KK in \<open>auto simp: c_def\<close>)
    ultimately show ?thesis by simp
  qed
  define G where "G j = (\<Sum>m\<in>K'. \<alpha> j m) / ?d" for j
  define R where "R l = (\<Sum>m\<in>K. \<alpha> m l) / ?d" for l
  have GR: "\<alpha> j l = G j + R l" if "j \<in> K" "l \<in> K'" for j l
    using sum[OF that] d0 unfolding G_def R_def by (simp add: field_simps)
  have "spectral K Y (\<lambda>k. cnj (G k)) *v w + spectral K' Y (\<lambda>k. cnj (R k)) *v w = (\<theta> * cinner e' w) *s e" for w
  proof -
    obtain j l where jl: "j \<in> K" "l \<in> K'" using ne[OF K(1)] ne[OF K'(1)] by blast
    have 1: "(\<Sum>m\<in>K. (cnj (\<alpha> m l) * cinner (Y m) w) *s Y m) = spectral K Y (\<lambda>k. cnj (G k)) *v w + cnj (R l) *s w"
    proof -
      have "(\<Sum>m\<in>K. (cnj (\<alpha> m l) * cinner (Y m) w) *s Y m) = (\<Sum>m\<in>K. (cnj (G m) * cinner (Y m) w) *s Y m + cnj (R l) *s (cinner (Y m) w *s Y m))"
        by (intro sum.cong refl) (simp add: GR jl distrib_right vec.scale_left_distrib vec.scale_scale)
      moreover have "(\<Sum>m\<in>K. cinner (Y m) w *s Y m) = w" using K(1) unfolding basis_on_def by blast
      ultimately show ?thesis unfolding spectral_vector sum.distrib vec.scale_sum_right[symmetric] by simp
    qed
    have 2: "(\<Sum>m\<in>K'. (cnj (\<alpha> j m) * cinner (Y m) w) *s Y m) = spectral K' Y (\<lambda>k. cnj (R k)) *v w + cnj (G j) *s w"
    proof -
      have "(\<Sum>m\<in>K'. (cnj (\<alpha> j m) * cinner (Y m) w) *s Y m) = (\<Sum>m\<in>K'. (cnj (R m) * cinner (Y m) w) *s Y m + cnj (G j) *s (cinner (Y m) w *s Y m))"
        by (intro sum.cong refl) (simp add: GR jl distrib_right vec.scale_left_distrib vec.scale_scale)
      moreover have "(\<Sum>m\<in>K'. cinner (Y m) w *s Y m) = w" using K'(1) unfolding basis_on_def by blast
      ultimately show ?thesis unfolding spectral_vector sum.distrib vec.scale_sum_right[symmetric] by simp
    qed
    show ?thesis using vec[OF jl, of w] unfolding 1 2 GR[OF jl] by (simp add: vec.scale_left_distrib algebra_simps)
  qed
  thus ?thesis using GR by blast
qed

end

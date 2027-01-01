theory Hermitian_Expansion
  imports Equiangular_Frame Entanglement_Breaking
begin

section \<open>Hermitian matrices in the basis of a decomposition\<close>

text \<open>The inner product $(A|B)=\mathrm{Tr}(A^*B)$ on $M_d$, and the expansion of a Hermitian matrix in
the matrices $x_kx_k^*$ of a normal decomposition.\<close>

definition hs :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex" where
  "hs A B = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (A $ i $ j) * B $ i $ j)"

lemma hermitian_entry: "cnj (A $ i $ j) = A $ j $ i" if "adj A = A"
proof -
  have "adj A $ j $ i = A $ j $ i" unfolding that ..
  thus ?thesis by (simp add: adj_def)
qed

lemma adj_outer: "adj (outer x y) = outer y x"
  by (simp add: adj_def outer_def vec_eq_iff)

lemma hs_commute: "hs B A = cnj (hs A B)"
  by (simp add: hs_def mult.commute)

lemma hs_outer_outer: "hs (outer a b) (outer u v) = cinner a u * cinner v b"
  unfolding hs_def outer_def cinner_def sum_product by (intro sum.cong refl) simp

lemma hs_outer: "adj A = A \<Longrightarrow> hs A (outer u v) = cinner v (A *v u)"
  unfolding hs_def outer_def cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left
  by (subst sum.swap, intro sum.cong refl) (simp add: hermitian_entry mult_ac)

lemma hs_sum_left: "hs (\<Sum>k\<in>K. c k *\<^sub>R A k) B = (\<Sum>k\<in>K. of_real (c k) * hs (A k) B)" if "finite K"
  using that
proof (induct K)
  case (insert a K)
  have "hs (r *\<^sub>R M' + M) B = of_real r * hs M' B + hs M B" for M M' r
    unfolding hs_def sum_distrib_left sum.distrib[symmetric]
    by (intro sum.cong refl) (simp add: algebra_simps scaleR_conv_of_real[of _ "_ :: complex"])
  thus ?case using insert by simp
qed (simp add: hs_def)

lemma hs_scale_left: "hs (\<chi> i j. c * A $ i $ j) B = cnj c * hs A B"
  by (simp add: hs_def sum_distrib_left mult_ac)

lemma hs_cnj_hermitian: "adj A = A \<Longrightarrow> adj B = B \<Longrightarrow> cnj (hs A B) = hs A B"
  unfolding hs_def cnj_sum complex_cnj_mult by (subst sum.swap) (intro sum.cong refl, simp add: hermitian_entry)

lemma inner_hs: "A \<bullet> B = Re (hs A B)"
  by (simp add: inner_vec_def hs_def inner_complex_def)

lemma hs_hermitian: "adj A = A \<Longrightarrow> adj B = B \<Longrightarrow> hs A B = of_real (A \<bullet> B)"
  using hs_cnj_hermitian[of A B] unfolding inner_hs by (simp add: complex_eq_iff)

lemma hs_one: "hs (mat 1) A = trace A"
  unfolding hs_def mat_def trace_def by (simp add: if_distrib[of "\<lambda>x. cnj x * _"] cong: if_cong)

lemma subspace_hermitian: "subspace {A :: complex ^ 'd ^ 'd. adj A = A}"
  unfolding subspace_def adj_def by (simp add: vec_eq_iff)

subsection \<open>Hermitian matrices in the basis of the $x_kx_k^*$\<close>

definition dual_coeff :: "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> real" where
  "dual_coeff t y k A = (real CARD('d) + t) / (real CARD('d) * t) * Re (cinner (y k) (A *v y k)) - Re (trace A) / (real CARD('d) * t)"

lemma linear_dual_coeff: "linear (dual_coeff t y k)"
proof (rule linearI)
  have a: "cinner u ((A + B) *v v) = cinner u (A *v v) + cinner u (B *v v)" for u v and A B :: "complex ^ 'a ^ 'a"
    by (simp add: matrix_vector_mult_add_rdistrib cinner_def sum.distrib distrib_left)
  have s: "cinner u ((c *\<^sub>R A) *v v) = of_real c * cinner u (A *v v)" for u v c and A :: "complex ^ 'a ^ 'a"
    unfolding cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)
  show "dual_coeff t y k (A + B) = dual_coeff t y k A + dual_coeff t y k B" for A B
    unfolding dual_coeff_def a by (simp add: trace_add distrib_left add_divide_distrib)
  have tr: "trace (c *\<^sub>R A) = of_real c * trace A" for c and A :: "complex ^ 'a ^ 'a"
    by (simp add: trace_def sum_distrib_left scaleR_conv_of_real[of _ "_ :: complex"])
  show "dual_coeff t y k (c *\<^sub>R A) = c *\<^sub>R dual_coeff t y k A" for c A
    unfolding dual_coeff_def s tr by (simp add: right_diff_distrib)
qed

lemma hermitian_expansion:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0" and t0: "t \<noteq> 0" and A: "adj A = A"
  shows "A = (\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R outer (x k) (x k))"
proof -
  let ?D = "real CARD('d)"
  have rt: "trace A = of_real (Re (trace A))"
    using hs_cnj_hermitian[of "mat 1" A] A unfolding hs_one by (simp add: complex_eq_iff adj_def mat_def vec_eq_iff)
  have ry: "cinner (y k) (A *v y k) = of_real (Re (cinner (y k) (A *v y k)))" for k
    using hs_cnj_hermitian[OF A, of "outer (y k) (y k)"] unfolding hs_outer[OF A] by (simp add: complex_eq_iff adj_outer)
  have "(\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R outer (x k) (x k)) $ a $ c = A $ a $ c" for a c
  proof -
    have q: "cinner (y m) (A *v y m) = (\<Sum>b\<in>UNIV. \<Sum>e\<in>UNIV. A $ b $ e * (y m $ e * cnj (y m $ b)))" for m
      unfolding cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left by (intro sum.cong refl) (simp add: mult_ac)
    have 1: "(\<Sum>m\<in>UNIV. cinner (y m) (A *v y m) * (x m $ a * cnj (x m $ c))) = of_real (?D / (?D + t)) * ((if a = c then trace A else 0) + of_real t * A $ a $ c)"
    proof -
      have "(\<Sum>m\<in>UNIV. cinner (y m) (A *v y m) * (x m $ a * cnj (x m $ c)))
          = (\<Sum>m\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>e\<in>UNIV. A $ b $ e * (x m $ a * cnj (x m $ c) * (y m $ e * cnj (y m $ b))))"
        unfolding q sum_distrib_right by (intro sum.cong refl) (simp only: mult_ac)
      also have "\<dots> = (\<Sum>b\<in>UNIV. \<Sum>e\<in>UNIV. \<Sum>m\<in>UNIV. A $ b $ e * (x m $ a * cnj (x m $ c) * (y m $ e * cnj (y m $ b))))"
        by (rule sum_rotate)
      also have "\<dots> = (\<Sum>b\<in>UNIV. \<Sum>e\<in>UNIV. of_real (?D / (?D + t)) * ((if e = b then (if a = c then A $ b $ e else 0) else 0) + of_real t * (if e = c then (if b = a then A $ b $ e else 0) else 0)))"
      proof (intro sum.cong refl)
        fix b e
        show "(\<Sum>m\<in>UNIV. A $ b $ e * (x m $ a * cnj (x m $ c) * (y m $ e * cnj (y m $ b))))
            = of_real (?D / (?D + t)) * ((if e = b then (if a = c then A $ b $ e else 0) else 0) + of_real t * (if e = c then (if b = a then A $ b $ e else 0) else 0))"
          unfolding sum_distrib_left[symmetric] normal_tensor_sum[OF N dt] by (auto simp: algebra_simps)
      qed
      also have "\<dots> = of_real (?D / (?D + t)) * ((if a = c then trace A else 0) + of_real t * A $ a $ c)"
        unfolding sum_distrib_left[symmetric] sum.distrib by (simp add: trace_def)
      finally show ?thesis .
    qed
    have 2: "(\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c)) = (if a = c then of_nat CARD('d) else 0)" by (rule sum_x_x[OF N dt])
    have "(\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R outer (x k) (x k)) $ a $ c
        = (\<Sum>k\<in>UNIV. of_real ((?D + t) / (?D * t)) * (cinner (y k) (A *v y k) * (x k $ a * cnj (x k $ c))) - trace A / of_real (?D * t) * (x k $ a * cnj (x k $ c)))"
      unfolding sum_component
    proof (rule sum.cong[OF refl])
      fix k
      have "(dual_coeff t y k A *\<^sub>R outer (x k) (x k)) $ a $ c = of_real (dual_coeff t y k A) * (x k $ a * cnj (x k $ c))"
        by (simp add: outer_def scaleR_conv_of_real[of _ "_ :: complex"])
      also have "complex_of_real (dual_coeff t y k A) = of_real ((?D + t) / (?D * t)) * cinner (y k) (A *v y k) - trace A / of_real (?D * t)"
        unfolding dual_coeff_def of_real_diff of_real_mult[of "(?D + t) / (?D * t)"] ry[symmetric] of_real_divide[of "Re (trace A)"] rt[symmetric] ..
      finally show "(dual_coeff t y k A *\<^sub>R outer (x k) (x k)) $ a $ c
          = of_real ((?D + t) / (?D * t)) * (cinner (y k) (A *v y k) * (x k $ a * cnj (x k $ c))) - trace A / of_real (?D * t) * (x k $ a * cnj (x k $ c))"
        by (simp only: left_diff_distrib mult.assoc)
    qed
    also have "\<dots> = of_real ((?D + t) / (?D * t)) * (of_real (?D / (?D + t)) * ((if a = c then trace A else 0) + of_real t * A $ a $ c)) - trace A / of_real (?D * t) * (if a = c then of_nat CARD('d) else 0)"
      unfolding sum_subtractf sum_distrib_left[symmetric] 1 2 ..
    also have "\<dots> = A $ a $ c"
    proof -
      have pq: "complex_of_real ((?D + t) / (?D * t)) * of_real (?D / (?D + t)) = 1 / of_real t"
        unfolding of_real_mult[symmetric] using dt t0 by simp
      have p: "of_real ((?D + t) / (?D * t)) * (of_real (?D / (?D + t)) * z) = z / of_real t" for z :: complex
        unfolding mult.assoc[symmetric] pq by simp
      have q: "trace A / of_real (?D * t) * (if a = c then of_nat CARD('d) else 0) = (if a = c then trace A else 0) / of_real t"
        by simp
      show ?thesis unfolding p q using t0 by (simp add: add_divide_distrib)
    qed
    finally show ?thesis .
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

end

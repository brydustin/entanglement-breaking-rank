theory Singular_Combinations
  imports "HOL-Computational_Algebra.Fundamental_Theorem_Algebra" Singular_Hermitian
begin

section \<open>Singular matrices in the span of two matrices\<close>

lemma det_pencil:
  fixes M N :: "complex ^ 3 ^ 3"
  shows "\<exists>b c. \<forall>l. det (mscale l M + N) = det N + b * l + c * l\<^sup>2 + det M * l ^ 3"
proof -
  define D :: "complex ^ 3 \<Rightarrow> complex ^ 3 \<Rightarrow> complex ^ 3 \<Rightarrow> complex" where
    "D r s t = r $ 1 * s $ 2 * t $ 3 + r $ 2 * s $ 3 * t $ 1 + r $ 3 * s $ 1 * t $ 2 - r $ 1 * s $ 3 * t $ 2 - r $ 2 * s $ 1 * t $ 3 - r $ 3 * s $ 2 * t $ 1" for r s t
  have d: "det X = D (X $ 1) (X $ 2) (X $ 3)" for X by (simp add: det_3 D_def)
  have e: "(mscale l M + N) $ i = l *s (M $ i) + N $ i" for l i by (simp add: vec_eq_iff)
  have "det (mscale l M + N) = det N + (D (M $ 1) (N $ 2) (N $ 3) + D (N $ 1) (M $ 2) (N $ 3) + D (N $ 1) (N $ 2) (M $ 3)) * l
      + (D (M $ 1) (M $ 2) (N $ 3) + D (M $ 1) (N $ 2) (M $ 3) + D (N $ 1) (M $ 2) (M $ 3)) * l\<^sup>2 + det M * l ^ 3" for l
    unfolding d e D_def vector_add_component vector_smult_component by (simp add: power2_eq_square power3_eq_cube algebra_simps)
  thus ?thesis by blast
qed

lemma singular_combination:
  fixes M N :: "complex ^ 3 ^ 3"
  shows "\<exists>a b. (a \<noteq> 0 \<or> b \<noteq> 0) \<and> det (mscale a M + mscale b N) = 0"
proof (cases "det M = 0")
  case True
  have "mscale 1 M + mscale 0 N = M" by (simp add: vec_eq_iff)
  thus ?thesis using True by (intro exI[of _ 1] exI[of _ 0]) simp
next
  case False
  obtain b c where e: "\<And>l. det (mscale l M + N) = det N + b * l + c * l\<^sup>2 + det M * l ^ 3" using det_pencil by blast
  let ?p = "[:det N, b, c, det M:]"
  have "degree ?p \<noteq> 0" using False by simp
  hence "\<not> constant (poly ?p)" unfolding constant_degree .
  then obtain l where l: "poly ?p l = 0" using fundamental_theorem_of_algebra by blast
  have "poly ?p l = det N + l * (b + l * (c + l * det M))" by simp
  also have "\<dots> = det (mscale l M + N)" unfolding e by algebra
  finally have "det (mscale l M + N) = 0" unfolding l by (rule sym)
  moreover have "mscale l M + mscale 1 N = mscale l M + N" by (simp add: vec_eq_iff)
  ultimately have "det (mscale l M + mscale 1 N) = 0" by (simp only:)
  thus ?thesis by (intro exI[of _ l] exI[of _ 1] conjI disjI2) (rule one_neq_zero)
qed

lemma singular_kernel:
  fixes M N :: "complex ^ 3 ^ 3"
  obtains a b v where "a \<noteq> 0 \<or> b \<noteq> 0" "v \<noteq> 0" "a *s (M *v v) + b *s (N *v v) = 0"
proof -
  obtain a b where ab: "a \<noteq> 0 \<or> b \<noteq> 0" "det (mscale a M + mscale b N) = 0" using singular_combination by blast
  obtain v where "v \<noteq> 0" "(mscale a M + mscale b N) *v v = 0" using kernel_of_singular[OF ab(2)] by blast
  thus ?thesis using that ab(1) by (simp add: matrix_vector_linear)
qed

end

theory Linked_Orbit_Bases
  imports One_Basis_Limits Entanglement_Breaking_Rank.Powers_Of_Two
begin

section \<open>The bases of the limits in dimension $2^n$\<close>

text \<open>For fixed $b$ the orbit vectors of $(1-\frac d2,1,\dots,1)$ are, up to signs, multiples of
$\frac2d\chi_b-\chi_b(a)e_a$.  The matrix \<open>orbit_reflection\<close> is diagonal in the bases for $b=i$ and $b=j$.\<close>

definition orbit_reflection :: "('d \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd" where
  "orbit_reflection \<omega> i j = (\<chi> u w. of_real ((if u = w then \<omega> i u * \<omega> j u else 0) - 2 / real CARD('d) * (\<omega> i u * \<omega> j w + \<omega> j u * \<omega> i w)))"

lemma orbit_reflection_commute: "orbit_reflection \<omega> i j = orbit_reflection \<omega> j i"
  by (simp add: orbit_reflection_def vec_eq_iff mult.commute add.commute)

lemma orbit_reflection_eigenvector:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>" and ij: "i \<noteq> j"
  shows "orbit_reflection \<omega> i j *v pauli_orbit p \<omega> a i (special_vector z (- of_real (real CARD('d) / 2)))
    = of_real (\<omega> i a * \<omega> j a) *s pauli_orbit p \<omega> a i (special_vector z (- of_real (real CARD('d) / 2)))" (is "?B *v ?y = _")
proof -
  let ?D = "real CARD('d)"
  note D = binary_groupD[OF G]
  have sq: "\<omega> b u * \<omega> b u = 1" for b u using D(7)[of b u] by auto
  have pz: "p u a = z \<longleftrightarrow> u = a" for u using D(1-4) by metis
  define f where "f w = \<omega> i a * (\<omega> i w * (if w = a then 1 - ?D / 2 else 1))" for w
  have y: "?y $ w = of_real (f w)" for w
    unfolding pauli_orbit_def special_vector_def vec_lambda_beta pz f_def D(5) by (simp add: mult_ac)
  have split: "f w = \<omega> i a * \<omega> i w - (if w = a then ?D / 2 * (\<omega> i a * \<omega> i a) else 0)" for w unfolding f_def by (simp add: algebra_simps)
  have "p i j \<noteq> z" using ij D(1-4) by metis
  hence o: "(\<Sum>w\<in>UNIV. \<omega> j w * \<omega> i w) = 0"
    using character_sum[OF G, of "p i j"] unfolding D(5) by (simp add: D(6)[of _ i] D(6)[of _ j] mult.commute)
  have s1: "(\<Sum>w\<in>UNIV. \<omega> j w * f w) = - (?D / 2 * \<omega> j a)"
  proof -
    have "(\<Sum>w\<in>UNIV. \<omega> j w * f w) = \<omega> i a * (\<Sum>w\<in>UNIV. \<omega> j w * \<omega> i w) - (\<Sum>w\<in>UNIV. if w = a then ?D / 2 * \<omega> j a else 0)"
      unfolding split sq sum_distrib_left sum_subtractf[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    thus ?thesis unfolding o by simp
  qed
  have s2: "(\<Sum>w\<in>UNIV. \<omega> i w * f w) = ?D / 2 * \<omega> i a"
  proof -
    have "(\<Sum>w\<in>UNIV. \<omega> i w * f w) = (\<Sum>w\<in>UNIV. \<omega> i a * (\<omega> i w * \<omega> i w)) - (\<Sum>w\<in>UNIV. if w = a then ?D / 2 * \<omega> i a else 0)"
      unfolding split sq sum_subtractf[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps sq)
    thus ?thesis unfolding sq by simp
  qed
  have "(?B *v ?y) $ u = (of_real (\<omega> i a * \<omega> j a) *s ?y) $ u" for u
  proof -
    have "(?B *v ?y) $ u = of_real (\<Sum>w\<in>UNIV. ((if u = w then \<omega> i u * \<omega> j u else 0) - 2 / ?D * (\<omega> i u * \<omega> j w + \<omega> j u * \<omega> i w)) * f w)"
      unfolding matrix_vector_mult_def orbit_reflection_def vec_lambda_beta y of_real_sum of_real_mult ..
    also have "(\<Sum>w\<in>UNIV. ((if u = w then \<omega> i u * \<omega> j u else 0) - 2 / ?D * (\<omega> i u * \<omega> j w + \<omega> j u * \<omega> i w)) * f w)
        = (\<Sum>w\<in>UNIV. if u = w then \<omega> i u * \<omega> j u * f u else 0) - 2 / ?D * (\<omega> i u * (\<Sum>w\<in>UNIV. \<omega> j w * f w) + \<omega> j u * (\<Sum>w\<in>UNIV. \<omega> i w * f w))"
      unfolding sum_distrib_left sum.distrib[symmetric] sum_subtractf[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    also have "\<dots> = \<omega> i u * \<omega> j u * f u + \<omega> i u * \<omega> j a - \<omega> j u * \<omega> i a"
      unfolding s1 s2 by (simp add: field_simps)
    also have "\<dots> = \<omega> i a * \<omega> j a * f u"
    proof (cases "u = a")
      case True
      show ?thesis unfolding True by simp
    next
      case False
      hence f: "f u = \<omega> i a * \<omega> i u" by (simp add: f_def)
      have "\<omega> i u * \<omega> j u * f u = \<omega> j u * \<omega> i a * (\<omega> i u * \<omega> i u)" "\<omega> i a * \<omega> j a * f u = \<omega> i u * \<omega> j a * (\<omega> i a * \<omega> i a)" unfolding f by (simp_all only: mult_ac)
      hence g: "\<omega> i u * \<omega> j u * f u = \<omega> j u * \<omega> i a" "\<omega> i a * \<omega> j a * f u = \<omega> i u * \<omega> j a" unfolding sq by (simp_all only: mult_1_right)
      show ?thesis unfolding g by simp
    qed
    finally show ?thesis by (simp only: y vector_smult_component of_real_mult)
  qed
  thus ?thesis unfolding vec_eq_iff by blast
qed

lemma orbit_reflection_not_scalar:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>" and ij: "i \<noteq> j" and d: "3 \<le> CARD('d)"
  shows "orbit_reflection \<omega> i j \<noteq> mscale c (mat 1)"
proof
  let ?y = "\<lambda>a. pauli_orbit p \<omega> a i (special_vector z (- of_real (real CARD('d) / 2)))"
  note D = binary_groupD[OF G]
  assume e: "orbit_reflection \<omega> i j = mscale c (mat 1)"
  have pz: "p u a = z \<longleftrightarrow> u = a" for u a using D(1-4) by metis
  have v: "c = of_real (\<omega> i a * \<omega> j a)" for a
  proof -
    have "?y a $ a = of_real (\<omega> i z) * (1 - of_real (real CARD('d) / 2))" by (simp add: pauli_orbit_def special_vector_def D(4))
    moreover have "1 - complex_of_real (real CARD('d) / 2) \<noteq> 0"
    proof -
      have "1 - real CARD('d) / 2 \<noteq> 0" using d by simp
      hence "complex_of_real (1 - real CARD('d) / 2) \<noteq> 0" by (simp only: of_real_eq_0_iff not_False_eq_True)
      thus ?thesis by (simp only: of_real_diff of_real_1 not_False_eq_True)
    qed
    moreover have "\<omega> i z \<noteq> 0" using D(7)[of i z] by auto
    ultimately have n: "?y a $ a \<noteq> 0" by simp
    have "(mscale c (mat 1) *v ?y a) $ u = (c *s ?y a) $ u" for u
    proof -
      have "(mscale c (mat 1) *v ?y a) $ u = (\<Sum>w\<in>UNIV. if u = w then c * ?y a $ w else 0)"
        unfolding matrix_vector_mult_def vec_lambda_beta by (rule sum.cong[OF refl]) (simp add: mat_def)
      thus ?thesis by simp
    qed
    hence "mscale c (mat 1) *v ?y a = c *s ?y a" unfolding vec_eq_iff by blast
    hence "c *s ?y a = of_real (\<omega> i a * \<omega> j a) *s ?y a" using orbit_reflection_eigenvector[OF G ij, of a] unfolding e by simp
    from arg_cong[OF this, of "\<lambda>v. v $ a"] have "c * ?y a $ a = of_real (\<omega> i a * \<omega> j a) * ?y a $ a" unfolding vector_smult_component .
    thus ?thesis using n by simp
  qed
  have "p i j \<noteq> z" using ij pz by blast
  then obtain b where "\<omega> b (p i j) = - 1" using D(8) by blast
  hence b: "\<omega> i b * \<omega> j b = - 1" by (simp only: D(5) D(6)[of b i] D(6)[of b j])
  have "\<omega> l z = 1" for l using D(5)[of l z z] D(3)[of z] D(7)[of l z] by auto
  hence "c = 1" using v[of z] by simp
  thus False using v[of b] unfolding b by simp
qed

end

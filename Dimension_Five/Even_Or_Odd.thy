theory Even_Or_Odd
  imports Lines
begin

section \<open>Planes with two symmetric lines\<close>

text \<open>Let $L=(1,\alpha,\beta)$ and $L'$ be real vectors.  If $|\langle L,v\rangle|=|\langle L',v\rangle|$ for all $v$ in a plane of
$\mathbb C^3$ (in the polarised form below), then $L'-\theta L$ is normal to the plane for a number $\theta$ of modulus one.\<close>

lemma equal_forms:
  fixes u1 u2 v1 v2 :: complex
  assumes 1: "cnj u1 * u1 = cnj v1 * v1" and 2: "cnj u2 * u2 = cnj v2 * v2" and 3: "cnj u1 * u2 = cnj v1 * v2"
  shows "\<exists>\<theta>. cmod \<theta> = 1 \<and> v1 = \<theta> * u1 \<and> v2 = \<theta> * u2"
proof -
  have m: "cmod z = cmod w" if "cnj z * z = cnj w * w" for z w
  proof -
    have "complex_of_real ((cmod z)\<^sup>2) = of_real ((cmod w)\<^sup>2)" using that unfolding complex_norm_square by (simp add: mult.commute)
    hence "(cmod z)\<^sup>2 = (cmod w)\<^sup>2" by (simp only: of_real_eq_iff)
    thus ?thesis by (simp add: power2_eq_iff_nonneg)
  qed
  show ?thesis
  proof (cases "u1 = 0")
    case False
    hence v: "v1 \<noteq> 0" using m[OF 1] by (metis norm_eq_zero)
    have "cmod (v1 / u1) = 1" using m[OF 1] False v by (simp add: norm_divide)
    moreover have "v2 = v1 / u1 * u2"
    proof -
      have "cnj v1 * (v1 * u2 - v2 * u1) = 0" using 1 3 by algebra
      hence "v1 * u2 = v2 * u1" using v by simp
      thus ?thesis using False by (simp add: field_simps)
    qed
    ultimately show ?thesis using False by (intro exI[of _ "v1 / u1"]) simp
  next
    case True
    hence v1: "v1 = 0" using 1 by simp
    show ?thesis
    proof (cases "u2 = 0")
      case True
      thus ?thesis using 2 v1 \<open>u1 = 0\<close> by (intro exI[of _ 1]) simp
    next
      case False
      show ?thesis
      proof (intro exI[of _ "v2 / u2"] conjI)
        show "cmod (v2 / u2) = 1" unfolding norm_divide m[OF 2, symmetric] using False by simp
      qed (use v1 True False in simp_all)
    qed
  qed
qed

text \<open>Two normals of one plane are proportional.\<close>

lemma proportional_normals:
  fixes p q r p' q' r' :: complex
  assumes c: "q * r' - r * q' \<noteq> 0 \<or> r * p' - p * r' \<noteq> 0 \<or> p * q' - q * p' \<noteq> 0"
    and n: "n0 * p + n1 * q + n2 * r = 0" "n0 * p' + n1 * q' + n2 * r' = 0" and m: "m0 * p + m1 * q + m2 * r = 0" "m0 * p' + m1 * q' + m2 * r' = 0"
  shows "n0 * m1 = n1 * m0" "n0 * m2 = n2 * m0" "n1 * m2 = n2 * m1"
proof -
  define c0 c1 c2 where "c0 = q * r' - r * q'" and "c1 = r * p' - p * r'" and "c2 = p * q' - q * p'"
  have N: "n1 * c0 = n0 * c1" "n2 * c0 = n0 * c2" "n2 * c1 = n1 * c2" unfolding c0_def c1_def c2_def using n by algebra+
  have M: "m1 * c0 = m0 * c1" "m2 * c0 = m0 * c2" "m2 * c1 = m1 * c2" unfolding c0_def c1_def c2_def using m by algebra+
  have "c0 \<noteq> 0 \<or> c1 \<noteq> 0 \<or> c2 \<noteq> 0" using c unfolding c0_def c1_def c2_def .
  moreover have "z * (n0 * m1 - n1 * m0) = 0 \<and> z * (n0 * m2 - n2 * m0) = 0 \<and> z * (n1 * m2 - n2 * m1) = 0" if "z \<in> {c0 * c0, c1 * c1, c2 * c2}" for z
    using that
  proof (elim insertE emptyE)
    assume z: "z = c0 * c0" show ?thesis unfolding z using N(1,2) M(1,2) by (intro conjI) algebra+
  next
    assume z: "z = c1 * c1" show ?thesis unfolding z using N(1,3) M(1,3) by (intro conjI) algebra+
  next
    assume z: "z = c2 * c2" show ?thesis unfolding z using N(2,3) M(2,3) by (intro conjI) algebra+
  qed
  ultimately have "n0 * m1 - n1 * m0 = 0 \<and> n0 * m2 - n2 * m0 = 0 \<and> n1 * m2 - n2 * m1 = 0" by (metis insertI1 insertI2 mult_eq_0_iff)
  thus "n0 * m1 = n1 * m0" "n0 * m2 = n2 * m0" "n1 * m2 = n2 * m1" by simp_all
qed

lemma unimodular_square: "cmod \<theta> = 1 \<Longrightarrow> \<exists>c s :: real. c * c + s * s = 1 \<and> \<theta> = Complex c s * Complex c s"
proof -
  assume "cmod \<theta> = 1"
  then obtain a where a: "\<theta> = cis a" using complex_norm_eq_1_exp[of \<theta>] by (metis cis_conv_exp mult.commute)
  have "cos (a / 2) * cos (a / 2) + sin (a / 2) * sin (a / 2) = 1" using sin_cos_squared_add[of "a / 2"] by (simp add: power2_eq_square add.commute)
  moreover have "\<theta> = Complex (cos (a / 2)) (sin (a / 2)) * Complex (cos (a / 2)) (sin (a / 2))"
    unfolding a cis.ctr[symmetric] cis_mult by simp
  ultimately show ?thesis by blast
qed

text \<open>In the coordinates $v=(p,\bar e_1q,\bar e_2r,e_2r,e_1q)$ with $e_1=c_a+is_a$ and $e_2=c_b+is_b$ the Fourier transform has
the real coefficients below.\<close>

lemma two_symmetric_lines:
  fixes p q r p' q' r' :: complex and ca sa cb sb c1 s1 c2 s2 :: real
  assumes a: "ca * ca + sa * sa = 1" and b: "cb * cb + sb * sb = 1" and s: "s1 \<noteq> 0" "s2 \<noteq> 0" "c1 \<noteq> c2"
    and ind: "q * r' - r * q' \<noteq> 0 \<or> r * p' - p * r' \<noteq> 0 \<or> p * q' - q * p' \<noteq> 0"
  defines "F1 \<equiv> \<lambda>p q r. p + of_real (2 * (c1 * ca + s1 * sa)) * q + of_real (2 * (c2 * cb + s2 * sb)) * r"
    and "F4 \<equiv> \<lambda>p q r. p + of_real (2 * (c1 * ca - s1 * sa)) * q + of_real (2 * (c2 * cb - s2 * sb)) * r"
    and "F2 \<equiv> \<lambda>p q r. p + of_real (2 * (c2 * ca + s2 * sa)) * q + of_real (2 * (c1 * cb - s1 * sb)) * r"
    and "F3 \<equiv> \<lambda>p q r. p + of_real (2 * (c2 * ca - s2 * sa)) * q + of_real (2 * (c1 * cb + s1 * sb)) * r"
  assumes \<alpha>: "cmod \<alpha> = 1" "F4 p q r = \<alpha> * F1 p q r" "F4 p' q' r' = \<alpha> * F1 p' q' r'"
    and \<beta>: "cmod \<beta> = 1" "F3 p q r = \<beta> * F2 p q r" "F3 p' q' r' = \<beta> * F2 p' q' r'"
  shows "(sa = 0 \<or> q = 0 \<and> q' = 0) \<and> (sb = 0 \<or> r = 0 \<and> r' = 0) \<or> ca = 0 \<and> cb = 0 \<and> p = 0 \<and> p' = 0"
proof -
  obtain cA sA :: real where A: "cA * cA + sA * sA = 1" "\<alpha> = Complex cA sA * Complex cA sA" using unimodular_square[OF \<alpha>(1)] by blast
  obtain cB sB :: real where B: "cB * cB + sB * sB = 1" "\<beta> = Complex cB sB * Complex cB sB" using unimodular_square[OF \<beta>(1)] by blast
  let ?n1 = "Complex (c1 * ca * sA) (- (s1 * sa * cA))" and ?n2 = "Complex (c2 * cb * sA) (- (s2 * sb * cA))"
  let ?m1 = "Complex (c2 * ca * sB) (- (s2 * sa * cB))" and ?m2 = "Complex (c1 * cb * sB) (s1 * sb * cB)"
  have cn: "cnj (Complex c s) = of_real c - \<i> * of_real s" for c s by (simp add: complex_eq_iff)
  have ii: "\<i> * \<i> = - 1" by simp
  note ex = Complex_eq of_real_mult of_real_add of_real_diff of_real_minus of_real_numeral
  have un: "cnj (Complex c s) * (Complex c s * Complex c s * z) = Complex c s * z" if "c * c + s * s = 1" for c s z
  proof -
    have "cnj (Complex c s) * Complex c s = 1" using that by (simp add: complex_eq_iff)
    thus ?thesis by (simp add: mult.assoc[symmetric])
  qed
  have N: "of_real sA * P + 2 * ?n1 * Q + 2 * ?n2 * R = 0" if "F4 P Q R = \<alpha> * F1 P Q R" for P Q R
  proof -
    have "cnj (Complex cA sA) * F4 P Q R = Complex cA sA * F1 P Q R" unfolding that A(2) by (rule un[OF A(1)])
    hence "(of_real sA * P + 2 * ?n1 * Q + 2 * ?n2 * R) * (2 * \<i>) = 0" unfolding F1_def F4_def cn unfolding ex using ii by algebra
    thus ?thesis by simp
  qed
  have M: "of_real sB * P + 2 * ?m1 * Q + 2 * ?m2 * R = 0" if "F3 P Q R = \<beta> * F2 P Q R" for P Q R
  proof -
    have "cnj (Complex cB sB) * F3 P Q R = Complex cB sB * F2 P Q R" unfolding that B(2) by (rule un[OF B(1)])
    hence "(of_real sB * P + 2 * ?m1 * Q + 2 * ?m2 * R) * (2 * \<i>) = 0" unfolding F2_def F3_def cn unfolding ex using ii by algebra
    thus ?thesis by simp
  qed
  note n = N[OF \<alpha>(2)] N[OF \<alpha>(3)]
  note pr = proportional_normals[OF ind n M[OF \<beta>(2)] M[OF \<beta>(3)]]
  have r1: "sA * (c2 * ca * sB) = c1 * ca * sA * sB" and i1: "sA * (s2 * sa * cB) = s1 * sa * cA * sB"
    using arg_cong[OF pr(1), of Re] arg_cong[OF pr(1), of Im] by simp_all
  have r2: "sA * (c1 * cb * sB) = c2 * cb * sA * sB" and i2: "sA * (s1 * sb * cB) = - (s2 * sb * cA * sB)"
    using arg_cong[OF pr(2), of Re] arg_cong[OF pr(2), of Im] by (simp, simp add: mult_ac)
  have r3: "(c1 * ca * sA) * (c1 * cb * sB) + (s1 * sa * cA) * (s1 * sb * cB) = (c2 * cb * sA) * (c2 * ca * sB) - (s2 * sb * cA) * (s2 * sa * cB)"
    using arg_cong[OF pr(3), of Re] by simp
  have ss: "s1 * s1 + s2 * s2 \<noteq> 0" using s by (simp add: add_nonneg_eq_0_iff)
  show ?thesis
  proof (cases "sA = 0"; cases "sB = 0")
    assume 0: "sA = 0" "sB = 0"
    have cA: "cA \<noteq> 0" and cB: "cB \<noteq> 0" using A(1) B(1) 0 by auto
    have "(cA * cB) * ((sa * sb) * (s1 * s1 + s2 * s2)) = 0" using r3 0 by (simp add: algebra_simps)
    hence "sa = 0 \<or> sb = 0" using cA cB ss by (metis mult_eq_0_iff)
    moreover have "r = 0 \<and> r' = 0" if "sa = 0" "sb \<noteq> 0" using n 0 that cA s by (simp add: Complex_eq)
    moreover have "q = 0 \<and> q' = 0" if "sb = 0" "sa \<noteq> 0" using n 0 that cA s by (simp add: Complex_eq)
    ultimately show ?thesis by blast
  next
    assume 0: "sA = 0" "sB \<noteq> 0"
    hence "cA \<noteq> 0" using A(1) by auto
    thus ?thesis using i1 i2 0 s by simp
  next
    assume 0: "sA \<noteq> 0" "sB = 0"
    hence "cB \<noteq> 0" using B(1) by auto
    thus ?thesis using i1 i2 0 s by simp
  next
    assume 0: "sA \<noteq> 0" "sB \<noteq> 0"
    have "(sA * sB) * (ca * (c2 - c1)) = 0" "(sA * sB) * (cb * (c2 - c1)) = 0" using r1 r2 by algebra+
    hence c0: "ca = 0" "cb = 0" using 0 s(3) by (metis mult_eq_0_iff right_minus_eq)+
    have sa: "sa * sa = 1" "sb * sb = 1" using a b c0 by simp_all
    have j: "sA * cB * s2 = s1 * cA * sB" "sA * cB * s1 = - (s2 * cA * sB)" using i1 i2 sa by algebra+
    have "(sA * cB) * (s1 * s1 + s2 * s2) = 0" using j by algebra
    hence "cB = 0" using ss 0 by (metis mult_eq_0_iff)
    hence "cA = 0" using j(1) s 0 by simp
    hence "p = 0 \<and> p' = 0" using n c0 0 by (simp add: Complex_eq)
    thus ?thesis using c0 by blast
  qed
qed

end

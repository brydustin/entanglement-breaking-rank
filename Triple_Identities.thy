theory Triple_Identities
  imports Pauli_Triples Plane_Triples "HOL-Analysis.Cross3"
begin

section \<open>The identities for a triple of planes\<close>

unbundle cross3_syntax

text \<open>From here on $V_j^*V_k=e_{jk}Z_{jk}$ with $|e_{jk}|=1$ and $Z_{jk}=\frac13s_{jk}+n_{jk}\cdot\sigma$.
So $s_{jk}$ is as in the paper, and $n_{jk}$ is the vector of the paper divided by $\sqrt3$.  For a
triple, $m_i=3\,n_j\cdot n_k-\frac13s_js_k$.\<close>

definition pauli_mat :: "real \<Rightarrow> real ^ 3 \<Rightarrow> complex ^ 2 ^ 2" where
  "pauli_mat s n = pauli_form (s / 3) (n $ 1) (n $ 2) (n $ 3)"

definition triple_m :: "real \<Rightarrow> real \<Rightarrow> real ^ 3 \<Rightarrow> real ^ 3 \<Rightarrow> real" where
  "triple_m sj sk nj nk = 3 * (nj \<bullet> nk) - sj * sk / 3"

lemma triple_m_commute: "triple_m sj sk nj nk = triple_m sk sj nk nj"
  by (simp add: triple_m_def inner_commute mult.commute)

lemma triple_vector_forms:
  fixes n1 n2 n3 :: "real ^ 3" and s1 s2 s3 \<kappa> \<eta> :: real
  defines "m1 \<equiv> triple_m s2 s3 n2 n3" and "m2 \<equiv> triple_m s3 s1 n3 n1" and "m3 \<equiv> triple_m s1 s2 n1 n2"
  defines "r1 \<equiv> s1 - \<kappa> * m1" and "r2 \<equiv> s2 - \<kappa> * m2" and "r3 \<equiv> s3 - \<kappa> * m3"
      and "q1 \<equiv> m1 - \<kappa> * s1" and "q2 \<equiv> m2 - \<kappa> * s2"
  assumes n1: "n1 \<bullet> n1 = 1 / 3 + s1\<^sup>2 / 9" and n2: "n2 \<bullet> n2 = 1 / 3 + s2\<^sup>2 / 9"
    and M: "\<And>i j. (pauli_mat s2 n2 ** P ** pauli_mat s2 n2 + pauli_mat s1 n1 ** P ** pauli_mat s1 n1) $ i $ j
        + Complex \<kappa> (- \<eta>) * (pauli_mat s1 n1 ** Q ** pauli_mat s2 n2) $ i $ j
        + Complex \<kappa> \<eta> * (pauli_mat s2 n2 ** Q ** pauli_mat s1 n1) $ i $ j = mat (complex_of_real (4 / 9 - 4 * (s3 / 3)\<^sup>2)) $ i $ j"
    and P: "P = pauli_form (2 / 3 - 2 * (s3 / 3)\<^sup>2) (2 * (s3 / 3) * n3 $ 1) (2 * (s3 / 3) * n3 $ 2) (2 * (s3 / 3) * n3 $ 3)"
    and Q: "Q = pauli_form (- 4 / 3 * (s3 / 3)) (- 2 / 3 * n3 $ 1) (- 2 / 3 * n3 $ 2) (- 2 / 3 * n3 $ 3)"
  shows "s1 * r1 + s2 * r2 + s3 * r3 + s3 * triple_L \<kappa> s3 s1 s2 m3 m1 m2 + 9 * \<eta> * (n1 \<bullet> (n2 \<times> n3)) = 0"
    and "(r1 + s3 * q2) *\<^sub>R n1 + (r2 + s3 * q1) *\<^sub>R n2 - r3 *\<^sub>R n3
           + \<eta> *\<^sub>R (s1 *\<^sub>R (n2 \<times> n3) + s2 *\<^sub>R (n3 \<times> n1) - (2 * s3) *\<^sub>R (n1 \<times> n2)) = 0"
proof -
  have k: "(n1 $ 1)\<^sup>2 + (n1 $ 2)\<^sup>2 + (n1 $ 3)\<^sup>2 = 1 / 3 + (s1 / 3)\<^sup>2" "(n2 $ 1)\<^sup>2 + (n2 $ 2)\<^sup>2 + (n2 $ 3)\<^sup>2 = 1 / 3 + (s2 / 3)\<^sup>2"
    using n1 n2 by (simp_all add: inner_vec_def sum_3 power2_eq_square)
  note I = pauli_triple_identity[OF k M pauli_mat_def pauli_mat_def P Q]
  have e: "3 * (n2 $ 1 * n3 $ 1 + n2 $ 2 * n3 $ 2 + n2 $ 3 * n3 $ 3 - s2 / 3 * (s3 / 3)) = m1"
    "3 * (n3 $ 1 * n1 $ 1 + n3 $ 2 * n1 $ 2 + n3 $ 3 * n1 $ 3 - s3 / 3 * (s1 / 3)) = m2"
    "3 * (n1 $ 1 * n2 $ 1 + n1 $ 2 * n2 $ 2 + n1 $ 3 * n2 $ 3 - s1 / 3 * (s2 / 3)) = m3"
    by (simp_all add: m1_def m2_def m3_def triple_m_def inner_vec_def sum_3)
  have t: "3 * (s / 3) = s" for s :: real by simp
  note J = I[unfolded e t, folded q1_def q2_def r1_def r2_def r3_def]
  have "s1 * r1 + s2 * r2 + s3 * r3 + s3 * triple_L \<kappa> s3 s1 s2 m3 m1 m2 + 9 * \<eta> * (n1 \<bullet> (n2 \<times> n3))
      = 3 * (s1 / 3 * r1 + s2 / 3 * r2 + s3 / 3 * r3 + s3 / 3 * (r3 + s1 * q2 + s2 * q1)
           + 3 * \<eta> * (n1 $ 1 * (n2 $ 2 * n3 $ 3 - n2 $ 3 * n3 $ 2) + n1 $ 2 * (n2 $ 3 * n3 $ 1 - n2 $ 1 * n3 $ 3)
              + n1 $ 3 * (n2 $ 1 * n3 $ 2 - n2 $ 2 * n3 $ 1)))"
    by (simp add: triple_L_def q1_def q2_def r3_def cross3_def inner_vec_def sum_3 algebra_simps add_divide_distrib diff_divide_distrib)
  also have "\<dots> = 0" unfolding J(1) by simp
  finally show "s1 * r1 + s2 * r2 + s3 * r3 + s3 * triple_L \<kappa> s3 s1 s2 m3 m1 m2 + 9 * \<eta> * (n1 \<bullet> (n2 \<times> n3)) = 0" .
  show "(r1 + s3 * q2) *\<^sub>R n1 + (r2 + s3 * q1) *\<^sub>R n2 - r3 *\<^sub>R n3
           + \<eta> *\<^sub>R (s1 *\<^sub>R (n2 \<times> n3) + s2 *\<^sub>R (n3 \<times> n1) - (2 * s3) *\<^sub>R (n1 \<times> n2)) = 0"
    unfolding vec_eq_iff forall_3 using J(2,3,4)
    by (simp add: cross3_def algebra_simps)
qed

subsection \<open>Consequences of the three cyclic versions\<close>

lemma triple_consequences:
  fixes n1 n2 n3 :: "real ^ 3" and s1 s2 s3 \<kappa> \<eta> :: real
  defines "m1 \<equiv> triple_m s2 s3 n2 n3" and "m2 \<equiv> triple_m s3 s1 n3 n1" and "m3 \<equiv> triple_m s1 s2 n1 n2"
  defines "r1 \<equiv> s1 - \<kappa> * m1" and "r2 \<equiv> s2 - \<kappa> * m2" and "r3 \<equiv> s3 - \<kappa> * m3"
      and "q1 \<equiv> m1 - \<kappa> * s1" and "q2 \<equiv> m2 - \<kappa> * s2" and "q3 \<equiv> m3 - \<kappa> * s3"
  defines "L1 \<equiv> triple_L \<kappa> s1 s2 s3 m1 m2 m3" and "L2 \<equiv> triple_L \<kappa> s2 s3 s1 m2 m3 m1" and "L3 \<equiv> triple_L \<kappa> s3 s1 s2 m3 m1 m2"
  assumes n1: "n1 \<bullet> n1 = 1 / 3 + s1\<^sup>2 / 9" and n2: "n2 \<bullet> n2 = 1 / 3 + s2\<^sup>2 / 9" and n3: "n3 \<bullet> n3 = 1 / 3 + s3\<^sup>2 / 9"
    and S3: "s1 * r1 + s2 * r2 + s3 * r3 + s3 * L3 + 9 * \<eta> * (n1 \<bullet> (n2 \<times> n3)) = 0"
    and S1: "s2 * r2 + s3 * r3 + s1 * r1 + s1 * L1 + 9 * \<eta> * (n2 \<bullet> (n3 \<times> n1)) = 0"
    and S2: "s3 * r3 + s1 * r1 + s2 * r2 + s2 * L2 + 9 * \<eta> * (n3 \<bullet> (n1 \<times> n2)) = 0"
    and V3: "(r1 + s3 * q2) *\<^sub>R n1 + (r2 + s3 * q1) *\<^sub>R n2 - r3 *\<^sub>R n3
           + \<eta> *\<^sub>R (s1 *\<^sub>R (n2 \<times> n3) + s2 *\<^sub>R (n3 \<times> n1) - (2 * s3) *\<^sub>R (n1 \<times> n2)) = 0"
    and V1: "(r2 + s1 * q3) *\<^sub>R n2 + (r3 + s1 * q2) *\<^sub>R n3 - r1 *\<^sub>R n1
           + \<eta> *\<^sub>R (s2 *\<^sub>R (n3 \<times> n1) + s3 *\<^sub>R (n1 \<times> n2) - (2 * s1) *\<^sub>R (n2 \<times> n3)) = 0"
    and V2: "(r3 + s2 * q1) *\<^sub>R n3 + (r1 + s2 * q3) *\<^sub>R n1 - r2 *\<^sub>R n2
           + \<eta> *\<^sub>R (s3 *\<^sub>R (n1 \<times> n2) + s1 *\<^sub>R (n2 \<times> n3) - (2 * s2) *\<^sub>R (n3 \<times> n1)) = 0"
  shows "s1 * L1 = s3 * L3" and "s2 * L2 = s3 * L3"
    and "L1 *\<^sub>R n1 + L2 *\<^sub>R n2 + L3 *\<^sub>R n3 = 0"
    and "(1 - s3\<^sup>2) * (L3 + r3) + q3 * (s1 * m1 + s2 * m2 + 2 * s1 * s2 * s3) = 0"
    and "(L3 + r3) * (m1 + s3 * s2) + q3 * (s1 + s2 * m3) = 0"
    and "(L3 + r3) * (m2 + s3 * s1) + q3 * (s2 + s1 * m3) = 0"
proof -
  define D where "D = n1 \<bullet> (n2 \<times> n3)"
  have D2: "n2 \<bullet> (n3 \<times> n1) = D" and D3: "n3 \<bullet> (n1 \<times> n2) = D"
    by (simp_all add: D_def cross3_def inner_vec_def sum_3 algebra_simps)
  have L: "L1 = r1 + s2 * q3 + s3 * q2" "L2 = r2 + s3 * q1 + s1 * q3" "L3 = r3 + s1 * q2 + s2 * q1"
    by (simp_all add: L1_def L2_def L3_def triple_L_def r1_def r2_def r3_def q1_def q2_def q3_def)
  show a1: "s1 * L1 = s3 * L3" and a2: "s2 * L2 = s3 * L3"
    using S1 S2 S3 unfolding D2 D3 D_def[symmetric] by linarith+
  have "(L1 *\<^sub>R n1 + L2 *\<^sub>R n2 + L3 *\<^sub>R n3)
      = ((r1 + s3 * q2) *\<^sub>R n1 + (r2 + s3 * q1) *\<^sub>R n2 - r3 *\<^sub>R n3
           + \<eta> *\<^sub>R (s1 *\<^sub>R (n2 \<times> n3) + s2 *\<^sub>R (n3 \<times> n1) - (2 * s3) *\<^sub>R (n1 \<times> n2)))
      + ((r2 + s1 * q3) *\<^sub>R n2 + (r3 + s1 * q2) *\<^sub>R n3 - r1 *\<^sub>R n1
           + \<eta> *\<^sub>R (s2 *\<^sub>R (n3 \<times> n1) + s3 *\<^sub>R (n1 \<times> n2) - (2 * s1) *\<^sub>R (n2 \<times> n3)))
      + ((r3 + s2 * q1) *\<^sub>R n3 + (r1 + s2 * q3) *\<^sub>R n1 - r2 *\<^sub>R n2
           + \<eta> *\<^sub>R (s3 *\<^sub>R (n1 \<times> n2) + s1 *\<^sub>R (n2 \<times> n3) - (2 * s2) *\<^sub>R (n3 \<times> n1)))"
    unfolding L by (simp add: vec_eq_iff algebra_simps)
  thus a3: "L1 *\<^sub>R n1 + L2 *\<^sub>R n2 + L3 *\<^sub>R n3 = 0" unfolding V1 V2 V3 by simp
  have i12: "n1 \<bullet> n2 = m3 / 3 + s1 * s2 / 9" and i23: "n2 \<bullet> n3 = m1 / 3 + s2 * s3 / 9" and i31: "n3 \<bullet> n1 = m2 / 3 + s3 * s1 / 9"
    by (simp_all add: m1_def m2_def m3_def triple_m_def diff_divide_distrib)
  have c: "n3 \<bullet> (n2 \<times> n3) = 0" "n3 \<bullet> (n3 \<times> n1) = 0" "n1 \<bullet> (n3 \<times> n1) = 0" "n1 \<bullet> (n1 \<times> n2) = 0"
    "n2 \<bullet> (n2 \<times> n3) = 0" "n2 \<bullet> (n1 \<times> n2) = 0"
    by (simp_all add: cross3_def inner_vec_def sum_3 algebra_simps)
  have p3: "(r1 + s3 * q2) * (n3 \<bullet> n1) + (r2 + s3 * q1) * (n2 \<bullet> n3) - r3 * (n3 \<bullet> n3) - 2 * \<eta> * s3 * D = 0"
    using arg_cong[OF V3, of "\<lambda>v. n3 \<bullet> v"]
    by (simp add: inner_add_right inner_diff_right c D3 inner_commute[of n3 n2] algebra_simps)
  have p1: "(r1 + s3 * q2) * (n1 \<bullet> n1) + (r2 + s3 * q1) * (n1 \<bullet> n2) - r3 * (n3 \<bullet> n1) + \<eta> * s1 * D = 0"
    using arg_cong[OF V3, of "\<lambda>v. n1 \<bullet> v"]
    by (simp add: inner_add_right inner_diff_right c D_def[symmetric] inner_commute[of n1 n3] algebra_simps)
  have p2: "(r1 + s3 * q2) * (n1 \<bullet> n2) + (r2 + s3 * q1) * (n2 \<bullet> n2) - r3 * (n2 \<bullet> n3) + \<eta> * s2 * D = 0"
    using arg_cong[OF V3, of "\<lambda>v. n2 \<bullet> v"]
    by (simp add: inner_add_right inner_diff_right c D2 inner_commute[of n2 n1] algebra_simps)
  have l1: "L1 * (n1 \<bullet> n1) + L2 * (n1 \<bullet> n2) + L3 * (n3 \<bullet> n1) = 0"
    using arg_cong[OF a3, of "\<lambda>v. n1 \<bullet> v"] by (simp add: inner_add_right inner_commute[of n1 n3])
  have l2: "L1 * (n1 \<bullet> n2) + L2 * (n2 \<bullet> n2) + L3 * (n2 \<bullet> n3) = 0"
    using arg_cong[OF a3, of "\<lambda>v. n2 \<bullet> v"] by (simp add: inner_add_right inner_commute[of n2 n1])
  have l3: "L1 * (n3 \<bullet> n1) + L2 * (n2 \<bullet> n3) + L3 * (n3 \<bullet> n3) = 0"
    using arg_cong[OF a3, of "\<lambda>v. n3 \<bullet> v"] by (simp add: inner_add_right inner_commute[of n3 n2])
  have d: "9 * \<eta> * D = 2 * s1 * s2 * q3 - 2 * s3 * (L3 + r3)"
    using S3 a1 a2 L unfolding D_def[symmetric] by algebra
  note eqs = p1 p2 p3 l1 l2 l3 d a1 a2 L(1,2)
  show "(1 - s3\<^sup>2) * (L3 + r3) + q3 * (s1 * m1 + s2 * m2 + 2 * s1 * s2 * s3) = 0"
  proof -
    have "- (L3 + r3) * (n3 \<bullet> n3) - q3 * (s2 * (n3 \<bullet> n1) + s1 * (n2 \<bullet> n3)) - 2 * \<eta> * s3 * D = 0"
      using p3 l3 L(1,2) by algebra
    hence "9 * (- (L3 + r3) * (1 / 3 + s3\<^sup>2 / 9) - q3 * (s2 * (m2 / 3 + s3 * s1 / 9) + s1 * (m1 / 3 + s2 * s3 / 9))) - 2 * s3 * (9 * \<eta> * D) = 0"
      unfolding n3 i31 i23 by (simp add: algebra_simps)
    thus ?thesis unfolding d by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  qed
  show "(L3 + r3) * (m2 + s3 * s1) + q3 * (s2 + s1 * m3) = 0"
  proof -
    have "- (L3 + r3) * (n3 \<bullet> n1) - q3 * (s2 * (n1 \<bullet> n1) + s1 * (n1 \<bullet> n2)) + \<eta> * s1 * D = 0"
      using p1 l1 L(1,2) by algebra
    hence "9 * (- (L3 + r3) * (m2 / 3 + s3 * s1 / 9) - q3 * (s2 * (1 / 3 + s1\<^sup>2 / 9) + s1 * (m3 / 3 + s1 * s2 / 9))) + s1 * (9 * \<eta> * D) = 0"
      unfolding n1 i31 i12 by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
    thus ?thesis unfolding d by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  qed
  show "(L3 + r3) * (m1 + s3 * s2) + q3 * (s1 + s2 * m3) = 0"
  proof -
    have "- (L3 + r3) * (n2 \<bullet> n3) - q3 * (s2 * (n1 \<bullet> n2) + s1 * (n2 \<bullet> n2)) + \<eta> * s2 * D = 0"
      using p2 l2 L(1,2) by algebra
    hence "9 * (- (L3 + r3) * (m1 / 3 + s2 * s3 / 9) - q3 * (s2 * (m3 / 3 + s1 * s2 / 9) + s1 * (1 / 3 + s2\<^sup>2 / 9))) + s2 * (9 * \<eta> * D) = 0"
      unfolding n2 i23 i12 by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
    thus ?thesis unfolding d by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  qed
qed

end

theory Plane_Triples
  imports "HOL-Analysis.Analysis"
begin

section \<open>Triples of planes\<close>

text \<open>For three isometries $V_1,V_2,V_3:\mathbb C^2\to\mathbb C^4$ the products $V_j^*V_k$ are, up
to phases, Hermitian matrices $Z_i=N_i/\sqrt3$ with $N_i=s_i/\sqrt3+n_i\cdot\sigma$ and
$\det Z_i=-1/3$.  We write $n_i=(a_i,b_i,c_i)$.  The triple is described by $s_i$, by the scalar
products of the $n_i$, by their determinant $D$, and by the phase $\Psi$, with
$\kappa=\cos\Psi$ and $\varsigma=\sin\Psi$.\<close>

subsection \<open>The numbers of a triple\<close>

text \<open>For $\{i,j,k\}=\{1,2,3\}$ let $q_i=m_i-\kappa s_i$, $r_i=s_i-\kappa m_i$, and
$L_i=r_i+s_jq_k+s_kq_j$.\<close>

definition triple_L :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "triple_L \<kappa> si sj sk mi mj mk =
     (si - \<kappa> * mi) + sj * (mk - \<kappa> * sk) + sk * (mj - \<kappa> * sj)"


subsection \<open>The sum of squares\<close>

text \<open>If the $L_i$ satisfy $s_1L_1=s_2L_2=s_3L_3$ and $L_1n_1+L_2n_2+L_3n_3=0$, then $\sum_iL_i^2$
is a combination of terms that vanish after summation over all triples of planes.\<close>

lemma triple_square_identity:
  fixes s1 s2 s3 m1 m2 m3 \<kappa> L1 L2 L3 :: real and n1 n2 n3 :: "real ^ 3"
  assumes L1: "L1 = triple_L \<kappa> s1 s2 s3 m1 m2 m3" and L2: "L2 = triple_L \<kappa> s2 s3 s1 m2 m3 m1"
      and L3: "L3 = triple_L \<kappa> s3 s1 s2 m3 m1 m2"
      and n11: "3 * (n1 \<bullet> n1) = 1 + s1\<^sup>2 / 3" and n22: "3 * (n2 \<bullet> n2) = 1 + s2\<^sup>2 / 3" and n33: "3 * (n3 \<bullet> n3) = 1 + s3\<^sup>2 / 3"
      and n12: "3 * (n1 \<bullet> n2) = m3 + s1 * s2 / 3" and n23: "3 * (n2 \<bullet> n3) = m1 + s2 * s3 / 3" and n31: "3 * (n3 \<bullet> n1) = m2 + s3 * s1 / 3"
      and eq12: "s1 * L1 = s2 * L2" and eq23: "s2 * L2 = s3 * L3"
      and lin: "L1 *\<^sub>R n1 + L2 *\<^sub>R n2 + L3 *\<^sub>R n3 = 0"
  shows "L1\<^sup>2 + L2\<^sup>2 + L3\<^sup>2 + (s1^3 * L1 + s2^3 * L2 + s3^3 * L3)
         + \<kappa> * (m1 * L1 + m2 * L2 + m3 * L3)
         + 2 * \<kappa> * (s2 * s3 * L1 + s3 * s1 * L2 + s1 * s2 * L3) = 0"
proof -
  have n21: "n2 \<bullet> n1 = n1 \<bullet> n2" and n32: "n3 \<bullet> n2 = n2 \<bullet> n3" and n13: "n1 \<bullet> n3 = n3 \<bullet> n1"
    by (rule inner_commute)+
  have p: "L1 * (n1 \<bullet> v) + L2 * (n2 \<bullet> v) + L3 * (n3 \<bullet> v) = 0" for v
    using arg_cong[OF lin, of "\<lambda>u. u \<bullet> v"] by (simp add: inner_add_left)
  have p1: "L1 * (1 + s1\<^sup>2 / 3) + L2 * (m3 + s1 * s2 / 3) + L3 * (m2 + s3 * s1 / 3) = 0"
    using p[of n1] n11 n12 n31 n21 by algebra
  have p2: "L1 * (m3 + s1 * s2 / 3) + L2 * (1 + s2\<^sup>2 / 3) + L3 * (m1 + s2 * s3 / 3) = 0"
    using p[of n2] n22 n12 n23 n32 by algebra
  have p3: "L1 * (m2 + s3 * s1 / 3) + L2 * (m1 + s2 * s3 / 3) + L3 * (1 + s3\<^sup>2 / 3) = 0"
    using p[of n3] n33 n23 n31 n13 by algebra
  have q1: "(1 + s1\<^sup>2) * L1 + m3 * L2 + m2 * L3 = 0"
  proof -
    have "(1 + s1\<^sup>2) * L1 + m3 * L2 + m2 * L3 = (L1 * (1 + s1\<^sup>2 / 3) + L2 * (m3 + s1 * s2 / 3) + L3 * (m2 + s3 * s1 / 3))
        + (s1 / 3) * ((s1 * L1 - s2 * L2) + (s1 * L1 - s3 * L3))"
      by (simp add: algebra_simps power2_eq_square)
    thus ?thesis unfolding p1 using eq12 eq23 by simp
  qed
  have q2: "(1 + s2\<^sup>2) * L2 + m1 * L3 + m3 * L1 = 0"
  proof -
    have "(1 + s2\<^sup>2) * L2 + m1 * L3 + m3 * L1 = (L1 * (m3 + s1 * s2 / 3) + L2 * (1 + s2\<^sup>2 / 3) + L3 * (m1 + s2 * s3 / 3))
        + (s2 / 3) * ((s2 * L2 - s1 * L1) + (s2 * L2 - s3 * L3))"
      by (simp add: algebra_simps power2_eq_square)
    thus ?thesis unfolding p2 using eq12 eq23 by simp
  qed
  have q3: "(1 + s3\<^sup>2) * L3 + m2 * L1 + m1 * L2 = 0"
  proof -
    have "(1 + s3\<^sup>2) * L3 + m2 * L1 + m1 * L2 = (L1 * (m2 + s3 * s1 / 3) + L2 * (m1 + s2 * s3 / 3) + L3 * (1 + s3\<^sup>2 / 3))
        + (s3 / 3) * ((s3 * L3 - s1 * L1) + (s3 * L3 - s2 * L2))"
      by (simp add: algebra_simps power2_eq_square)
    thus ?thesis unfolding p3 using eq12 eq23 by simp
  qed
  have d1: "s2 * m3 + s3 * m2 = L1 - s1 + \<kappa> * m1 + 2 * \<kappa> * (s2 * s3)"
    and d2: "s3 * m1 + s1 * m3 = L2 - s2 + \<kappa> * m2 + 2 * \<kappa> * (s3 * s1)"
    and d3: "s1 * m2 + s2 * m1 = L3 - s3 + \<kappa> * m3 + 2 * \<kappa> * (s1 * s2)"
    unfolding L1 L2 L3 triple_L_def by (simp_all add: algebra_simps)
  have "0 = s1 * ((1 + s1\<^sup>2) * L1 + m3 * L2 + m2 * L3) + s2 * ((1 + s2\<^sup>2) * L2 + m1 * L3 + m3 * L1)
          + s3 * ((1 + s3\<^sup>2) * L3 + m2 * L1 + m1 * L2)" unfolding q1 q2 q3 by simp
  also have "\<dots> = s1 * L1 + s2 * L2 + s3 * L3 + (s1^3 * L1 + s2^3 * L2 + s3^3 * L3)
      + L1 * (s2 * m3 + s3 * m2) + L2 * (s3 * m1 + s1 * m3) + L3 * (s1 * m2 + s2 * m1)"
    by (simp add: algebra_simps power2_eq_square power3_eq_cube)
  finally show ?thesis unfolding d1 d2 d3 by (simp add: algebra_simps power2_eq_square)
qed

end

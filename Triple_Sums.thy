theory Triple_Sums
  imports Third_Plane_Sums
begin

section \<open>The eleven sums over the third plane\<close>

definition lin2 :: "(2 \<Rightarrow> 2 \<Rightarrow> complex) \<Rightarrow> complex ^ 2 ^ 2 \<Rightarrow> complex" where
  "lin2 l Z = (\<Sum>\<alpha>\<in>UNIV. \<Sum>\<beta>\<in>UNIV. l \<alpha> \<beta> * Z $ \<alpha> $ \<beta>)"

lemma lin2_sum:
  "(\<Sum>k\<in>K. c k * (lin2 l (Z k) * lin2 l' (W k) * w k))
    = (\<Sum>\<alpha>\<in>UNIV. \<Sum>\<beta>\<in>UNIV. \<Sum>\<alpha>'\<in>UNIV. \<Sum>\<beta>'\<in>UNIV. l \<alpha> \<beta> * l' \<alpha>' \<beta>' * (\<Sum>k\<in>K. c k * (Z k $ \<alpha> $ \<beta> * W k $ \<alpha>' $ \<beta>' * w k)))"
  unfolding lin2_def sum_2 sum_distrib_left sum.distrib[symmetric]
  by (rule sum.cong[OF refl]) algebra

lemma lin2_sum1:
  "(\<Sum>k\<in>K. c k * (lin2 l (Z k) * lin2 l' (W k)))
    = (\<Sum>\<alpha>\<in>UNIV. \<Sum>\<beta>\<in>UNIV. \<Sum>\<alpha>'\<in>UNIV. \<Sum>\<beta>'\<in>UNIV. l \<alpha> \<beta> * l' \<alpha>' \<beta>' * (\<Sum>k\<in>K. c k * (Z k $ \<alpha> $ \<beta> * W k $ \<alpha>' $ \<beta>')))"
  using lin2_sum[of c l Z l' W "\<lambda>_. 1" K] by simp

text \<open>For $Z=\frac13s+n\cdot\sigma$ the two functionals below have the values $s$ and
$3\,n\cdot n'-\frac13ss'$, where $Z'=\frac13s'+n'\cdot\sigma$ is fixed.\<close>

definition trace_form :: "2 \<Rightarrow> 2 \<Rightarrow> complex" where
  "trace_form \<alpha> \<beta> = (if \<alpha> = \<beta> then 3 / 2 else 0)"

definition m_form :: "complex ^ 2 ^ 2 \<Rightarrow> 2 \<Rightarrow> 2 \<Rightarrow> complex" where
  "m_form Z \<alpha> \<beta> = 3 / 2 * Z $ \<beta> $ \<alpha> - (if \<alpha> = \<beta> then 3 / 2 * (Z $ 1 $ 1 + Z $ 2 $ 2) else 0)"

lemma trace_form_value: "lin2 trace_form (pauli_mat s n) = of_real s"
  by (simp add: lin2_def sum_2 trace_form_def pauli_mat_entries complex_eq_iff algebra_simps add_divide_distrib diff_divide_distrib)

lemma m_form_value: "lin2 (m_form (pauli_mat s' n')) (pauli_mat s n) = of_real (triple_m s s' n n')"
  by (simp add: lin2_def sum_2 m_form_def pauli_mat_entries complex_eq_iff triple_m_def inner_vec_def sum_3 algebra_simps add_divide_distrib diff_divide_distrib)

lemma triple_m_entries:
  "of_real (triple_m s1 s2 n1 n2) = 3 / 2 * (pauli_mat s2 n2 $ 1 $ 2 * pauli_mat s1 n1 $ 2 $ 1 + pauli_mat s2 n2 $ 2 $ 1 * pauli_mat s1 n1 $ 1 $ 2
     - pauli_mat s2 n2 $ 1 $ 1 * pauli_mat s1 n1 $ 2 $ 2 - pauli_mat s2 n2 $ 2 $ 2 * pauli_mat s1 n1 $ 1 $ 1)"
  unfolding pauli_mat_entries triple_m_def
  by (simp add: complex_eq_iff inner_vec_def sum_3 algebra_simps add_divide_distrib diff_divide_distrib)

theorem triple_sums_complex:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and ij: "i \<noteq> j"
  defines "\<psi> \<equiv> \<lambda>k. tri_phase e i j k" and "K \<equiv> UNIV - {i, j}" and "r \<equiv> of_real (s i j) :: complex"
    and "s1 \<equiv> \<lambda>k. of_real (s j k) :: complex" and "s2 \<equiv> \<lambda>k. of_real (s k i) :: complex"
    and "m1 \<equiv> \<lambda>k. of_real (tri_m s n i j k) :: complex" and "m2 \<equiv> \<lambda>k. of_real (tri_m s n j k i) :: complex"
    and "m3 \<equiv> \<lambda>k. of_real (tri_m s n k i j) :: complex"
  shows "(\<Sum>k\<in>K. s2 k * s2 k) = 9 - r\<^sup>2" and "(\<Sum>k\<in>K. s2 k * m1 k) = - 4 * r" and "(\<Sum>k\<in>K. m1 k * m1 k) = 5 + 3 * r\<^sup>2"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * m3 k) = 6 * r" and "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * s1 k)) = 0"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * (m1 k * m2 k)) = 0"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * m2 k)) = 3 + r\<^sup>2" and "(\<Sum>k\<in>K. cnj (\<psi> k) * (m1 k * s1 k)) = 3 + r\<^sup>2"
    and "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (s2 k * s2 k)) = 3 * r\<^sup>2 - 3" and "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (s2 k * m1 k)) = 4 * r"
    and "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (m1 k * m1 k)) = 1 - r\<^sup>2"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * s2 k * m3 k)) = 3 * r + r ^ 3" and "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * m1 k * m3 k)) = 0"
proof -
  define Z2 where "Z2 k = pauli_mat (s k i) (n k i)" for k
  define Z1 where "Z1 k = pauli_mat (s j k) (n j k)" for k
  define Z3 where "Z3 = pauli_mat (s i j) (n i j)"
  define a b c d' where "a = Z3 $ 1 $ 1" and "b = Z3 $ 1 $ 2" and "c = Z3 $ 2 $ 1" and "d' = Z3 $ 2 $ 2"
  note Zs = a_def[symmetric] b_def[symmetric] c_def[symmetric] d'_def[symmetric]
  have "a * d' - b * c = - 1 / 3"
    unfolding a_def b_def c_def d'_def Z3_def by (rule pauli_mat_det[OF plane_dataD(5)[OF D ij]])
  hence det: "3 * (b * c - a * d') = 1" by (simp add: field_simps)
  have tr: "r = 3 / 2 * (a + d')"
    unfolding a_def d'_def Z3_def r_def pauli_mat_entries by (simp add: complex_eq_iff)
  have v: "s2 k = lin2 trace_form (Z2 k)" "s1 k = lin2 trace_form (Z1 k)"
    "m1 k = lin2 (m_form Z3) (Z2 k)" "m2 k = lin2 (m_form Z3) (Z1 k)" for k
    unfolding s1_def s2_def m1_def m2_def Z1_def Z2_def Z3_def trace_form_value m_form_value tri_m_def
    by (simp_all add: triple_m_commute)
  have m3: "m3 k = 3 / 2 * (Z2 k $ 1 $ 2 * Z1 k $ 2 $ 1 + Z2 k $ 2 $ 1 * Z1 k $ 1 $ 2 - Z2 k $ 1 $ 1 * Z1 k $ 2 $ 2 - Z2 k $ 2 $ 2 * Z1 k $ 1 $ 1)" for k
    unfolding m3_def tri_m_def triple_m_entries Z1_def Z2_def ..
  let ?\<delta> = "\<lambda>\<alpha> \<beta> :: 2. if \<alpha> = \<beta> then 1 else 0 :: complex"
  have T1: "(\<Sum>k\<in>K. Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>') = 4 * ?\<delta> \<beta> \<alpha>' * ?\<delta> \<alpha> \<beta>' - ?\<delta> \<alpha> \<beta> * ?\<delta> \<beta>' \<alpha>' - Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>'" for \<alpha> \<beta> \<alpha>' \<beta>'
    unfolding K_def Z2_def Z3_def by (rule third_sums(1)[OF F D d ij])
  have T2: "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<alpha>' $ \<beta>')) = 4 * ?\<delta> \<beta> \<alpha>' * Z3 $ \<alpha> $ \<beta>' - ?\<delta> \<alpha> \<beta> * Z3 $ \<alpha>' $ \<beta>' - ?\<delta> \<beta>' \<alpha>' * Z3 $ \<alpha> $ \<beta>" for \<alpha> \<beta> \<alpha>' \<beta>'
    unfolding K_def Z2_def Z1_def Z3_def \<psi>_def by (rule third_sums(2)[OF F D d ij])
  have T3: "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>'))
      = 3 * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') - ?\<delta> \<alpha> \<beta> * ?\<delta> \<alpha>' \<beta>' + 4 / 3 * sgn2 \<alpha> \<alpha>' * sgn2 \<beta> \<beta>'" for \<alpha> \<beta> \<alpha>' \<beta>'
    unfolding K_def Z2_def Z3_def \<psi>_def by (rule third_sums_minors(1)[OF F D d ij])
  have T4: "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * m3 k))
      = r * (?\<delta> \<alpha> \<beta> * ?\<delta> \<alpha>' \<beta>' + Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>')
        - 2 * sgn2 \<beta> \<beta>' * (?\<delta> \<alpha> 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * ?\<delta> \<alpha>' 1 - ?\<delta> \<alpha> 2 * Z3 $ \<alpha>' $ 1 + Z3 $ \<alpha> $ 1 * ?\<delta> \<alpha>' 2)" for \<alpha> \<beta> \<alpha>' \<beta>'
    unfolding K_def Z2_def Z3_def \<psi>_def m3_def r_def by (rule third_sums_minors(2)[OF F D d ij])
  note L1 = lin2_sum1[of "\<lambda>_. 1", unfolded mult_1_left]
  note ev = sum_2 trace_form_def m_form_def sgn2_def one_neq_two if_True if_False simp_thms refl
  show "(\<Sum>k\<in>K. s2 k * s2 k) = 9 - r\<^sup>2"
    unfolding v L1 T1 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. s2 k * m1 k) = - 4 * r"
    unfolding v L1 T1 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. m1 k * m1 k) = 5 + 3 * r\<^sup>2"
    unfolding v L1 T1 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * s1 k)) = 0"
    unfolding v lin2_sum1 T2 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (m1 k * m2 k)) = 0"
    unfolding v lin2_sum1 T2 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * m2 k)) = 3 + r\<^sup>2"
    unfolding v lin2_sum1 T2 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (m1 k * s1 k)) = 3 + r\<^sup>2"
    unfolding v lin2_sum1 T2 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (s2 k * s2 k)) = 3 * r\<^sup>2 - 3"
    unfolding v lin2_sum1 T3 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (s2 k * m1 k)) = 4 * r"
    unfolding v lin2_sum1 T3 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (m1 k * m1 k)) = 1 - r\<^sup>2"
    unfolding v lin2_sum1 T3 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * s2 k * m3 k)) = 3 * r + r ^ 3"
    unfolding v lin2_sum T4 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (s2 k * m1 k * m3 k)) = 0"
    unfolding v lin2_sum T4 tr by (simp only: ev Zs) (algebra | (insert det, algebra))
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * m3 k) = 6 * r"
  proof -
    have M: "(\<Sum>k\<in>K. cnj (\<psi> k) * m3 k) = 3 / 2 * ((\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ 1 $ 2 * Z1 k $ 2 $ 1)) + (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ 2 $ 1 * Z1 k $ 1 $ 2))
        - (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ 1 $ 1 * Z1 k $ 2 $ 2)) - (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ 2 $ 2 * Z1 k $ 1 $ 1)))"
      unfolding m3 sum_distrib_left sum.distrib[symmetric] sum_subtractf[symmetric]
      by (rule sum.cong[OF refl]) algebra
    show ?thesis unfolding M T2 tr by (simp only: ev Zs) algebra
  qed
qed

end

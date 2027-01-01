theory Meeting_Planes
  imports Plane_Basis_Change
begin

section \<open>No two planes meet\<close>

subsection \<open>Step 1: two types of planes\<close>

lemma meeting_planesD:
  assumes "meeting_planes (V :: 'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite) e s n i j"
  shows "plane_frame V" "plane_data V e s n" "CARD('d) = 4" "CARD('k) = 16" "i \<noteq> j" "s i j = 1" "n i j = vector [0, 0, 2 / 3]"
    and "l \<noteq> i \<Longrightarrow> e i l = 1"
  using assms unfolding meeting_planes_def by blast+

lemma common_vector:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j"
  shows "V i $ p $ 1 = V j $ p $ 1"
proof -
  note M' = meeting_planesD[OF M]
  have G: "(adj (V i) ** V j) $ 1 $ 1 = 1" "(adj (V j) ** V i) $ 1 $ 1 = 1"
    unfolding plane_dataD(6)[OF M'(2) M'(5)] product_swapped[OF M'(2) M'(5)] M'(6,7) M'(8)[OF M'(5)[symmetric]]
    by (simp_all add: pauli_mat_entries complex_eq_iff)
  have I: "(adj (V k) ** V k) $ 1 $ 1 = 1" for k unfolding plane_frameD(1)[OF M'(1)] by (simp add: mat_def)
  have "(\<Sum>p\<in>UNIV. (V i $ p $ 1 - V j $ p $ 1) * cnj (V i $ p $ 1 - V j $ p $ 1))
      = (adj (V i) ** V i) $ 1 $ 1 - (adj (V j) ** V i) $ 1 $ 1 - (adj (V i) ** V j) $ 1 $ 1 + (adj (V j) ** V j) $ 1 $ 1"
    unfolding product_entry sum_subtractf[symmetric] sum.distrib[symmetric]
    by (rule sum.cong[OF refl]) (simp only: complex_cnj_diff, algebra)
  hence "(\<Sum>p\<in>UNIV. complex_of_real ((cmod (V i $ p $ 1 - V j $ p $ 1))\<^sup>2)) = 0" unfolding G I complex_norm_square by simp
  hence "(\<Sum>p\<in>UNIV. (cmod (V i $ p $ 1 - V j $ p $ 1))\<^sup>2) = 0" by (simp only: of_real_sum[symmetric] of_real_eq_0_iff)
  thus ?thesis by (simp add: sum_nonneg_eq_0_iff)
qed

text \<open>The number $c_l=\langle v,V_le_1\rangle$, where $v$ is the common vector.\<close>

lemma two_types:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j" and l: "l \<noteq> i" "l \<noteq> j" and c: "(adj (V i) ** V l) $ 1 $ 1 \<noteq> 0"
  shows "s l i \<noteq> 0" and "n l i $ 3 = 2 / 3 * s l i"
    and "(adj (V j) ** V l) $ \<alpha> $ \<beta> = (adj (V i) ** V l) $ \<alpha> $ \<beta>"
proof -
  note M' = meeting_planesD[OF M]
  note D = M'(2) and ij = M'(5)
  let ?K = "UNIV - {i, j}"
  define c' where "c' l = s l i / 3 + n l i $ 3" for l
  define \<kappa> where "\<kappa> l = Re (tri_phase e i j l)" for l
  have Dl: "(adj (V i) ** V l) $ \<alpha> $ \<beta> = pauli_mat (s l i) (n l i) $ \<alpha> $ \<beta>" if "l \<noteq> i" for l \<alpha> \<beta>
    unfolding product_swapped[OF D that] using plane_dataD(2)[OF D that[symmetric]] M'(8)[OF that] by simp
  have c1: "(adj (V i) ** V l) $ 1 $ 1 = of_real (c' l)" if "l \<noteq> i" for l
    unfolding Dl[OF that] pauli_mat_entries c'_def by (simp add: complex_eq_iff)
  have col: "(adj (V j) ** V l) $ 1 $ \<beta> = (adj (V i) ** V l) $ 1 $ \<beta>" for l \<beta>
    unfolding product_entry common_vector[OF M] ..
  have ph: "tri_phase e i j l = e j l" if "l \<noteq> i" for l
    unfolding tri_phase_def using plane_dataD(2)[OF D that[symmetric]] M'(8)[OF that] M'(8)[OF ij[symmetric]] by simp
  have n3: "3 * (x \<bullet> n i j) = 2 * x $ 3" "3 * (n i j \<bullet> x) = 2 * x $ 3" for x
    unfolding M'(7) by (simp_all add: inner_vec_def sum_3)
  have m: "tri_m s n i j l = 2 * n l i $ 3 - s l i / 3" "tri_m s n j l i = 2 * n j l $ 3 - s j l / 3" for l
    unfolding tri_m_def triple_m_def n3 M'(6) by simp_all
  define E where "E l = 1 - \<kappa> l * tri_m s n l i j - (s j l)\<^sup>2 - (s l i)\<^sup>2 - 2 * \<kappa> l * (s l i * s j l)" for l
  have L: "1 - \<kappa> l * tri_m s n l i j + s j l * tri_m s n j l i + s l i * tri_m s n i j l - 2 * \<kappa> l * (s l i * s j l) = 0"
    if l: "l \<noteq> i" "l \<noteq> j" for l
  proof -
    have p: "tri_phase e l i j = tri_phase e i j l" by (simp add: tri_phase_def mult_ac)
    show ?thesis
      using triple_L_zero[OF M'(1,2,3,4) l(1) ij l(2)[symmetric]] unfolding tri_L_def triple_L_def p \<kappa>_def M'(6) by (simp add: algebra_simps)
  qed
  text \<open>If $c_l\ne0$, then $Z_{li}=\kappa Z_{jl}$ with $\kappa=\pm1$.\<close>
  have eq: "\<kappa> l * \<kappa> l = 1 \<and> e j l = of_real (\<kappa> l) \<and> s l i = \<kappa> l * s j l \<and> n l i = \<kappa> l *\<^sub>R n j l" if l: "l \<noteq> i" "l \<noteq> j" and c: "c' l \<noteq> 0" for l
  proof -
    let ?z = "s j l / 3 + n j l $ 3"
    note P = plane_dataD[OF D l(2)[symmetric]]
    have a: "e j l * of_real ?z = of_real (c' l)"
      using col[of l 1] unfolding c1[OF l(1)] P(6) pauli_mat_entries by (simp add: complex_eq_iff)
    have z: "?z \<noteq> 0"
    proof
      assume "?z = 0"
      from a[unfolded this] c show False by simp
    qed
    have "complex_of_real ?z \<noteq> 0" using z unfolding of_real_eq_0_iff .
    hence "e j l = of_real (c' l / ?z)" unfolding of_real_divide[of "c' l" ?z] using a by (rule eq_divide_imp)
    hence k: "e j l = of_real (\<kappa> l)" unfolding \<kappa>_def ph[OF l(1)] by simp
    have "\<bar>\<kappa> l\<bar> = 1" using P(1) unfolding k by simp
    hence kk: "\<kappa> l * \<kappa> l = 1" by (metis abs_mult_self_eq mult_1_left)
    have b: "of_real (\<kappa> l) * Complex (n j l $ 1) (- (n j l $ 2)) = Complex (n l i $ 1) (- (n l i $ 2))"
      using col[of l 2] unfolding Dl[OF l(1)] P(6) pauli_mat_entries k .
    have b1: "n l i $ 1 = \<kappa> l * n j l $ 1" "n l i $ 2 = \<kappa> l * n j l $ 2" using b by (simp_all add: complex_eq_iff)
    have a': "\<kappa> l * ?z = c' l" using a unfolding k of_real_mult[symmetric] of_real_eq_iff .
    have q: "(s a b / 3 + n a b $ 3) * (s a b / 3 - n a b $ 3) = (n a b $ 1)\<^sup>2 + (n a b $ 2)\<^sup>2 - 1 / 3" if "a \<noteq> b" for a b
      using plane_dataD(5)[OF D that] by (simp add: inner_vec_def sum_3 power2_eq_square algebra_simps)
    have "c' l * (s l i / 3 - n l i $ 3) = ?z * (s j l / 3 - n j l $ 3)"
      unfolding c'_def q[OF l(1)] q[OF l(2)[symmetric]] b1 power_mult_distrib using kk by (simp add: power2_eq_square)
    hence "?z * (\<kappa> l * (s l i / 3 - n l i $ 3)) = ?z * (s j l / 3 - n j l $ 3)" unfolding a'[symmetric] by (simp only: mult_ac)
    hence "\<kappa> l * (s l i / 3 - n l i $ 3) = s j l / 3 - n j l $ 3" using z by simp
    hence "\<kappa> l * (\<kappa> l * (s l i / 3 - n l i $ 3)) = \<kappa> l * (s j l / 3 - n j l $ 3)" by simp
    hence d: "s l i / 3 - n l i $ 3 = \<kappa> l * (s j l / 3 - n j l $ 3)" unfolding mult.assoc[symmetric] kk by simp
    have a'': "s l i / 3 + n l i $ 3 = \<kappa> l * (s j l / 3 + n j l $ 3)" using a' unfolding c'_def by simp
    have h: "s l i = \<kappa> l * s j l" "n l i $ 3 = \<kappa> l * n j l $ 3" using d a'' by (simp_all add: algebra_simps)
    have "n l i = \<kappa> l *\<^sub>R n j l" unfolding vec_eq_iff forall_3 using h(2) b1 by simp
    thus ?thesis using kk k h(1) by blast
  qed
  have A: "E l + 4 * (c' l)\<^sup>2 \<ge> 0 \<and> (E l + 4 * (c' l)\<^sup>2 = 0 \<longrightarrow> c' l \<noteq> 0 \<longrightarrow> s l i \<noteq> 0 \<and> n l i $ 3 = 2 / 3 * s l i)" if l: "l \<noteq> i" "l \<noteq> j" for l
  proof (cases "c' l = 0")
    case True
    have "e j l * of_real (s j l / 3 + n j l $ 3) = of_real (c' l)"
      using col[of l 1] unfolding c1[OF l(1)] plane_dataD(6)[OF D l(2)[symmetric]] pauli_mat_entries by (simp add: complex_eq_iff)
    moreover have "e j l \<noteq> 0" using plane_dataD(1)[OF D l(2)[symmetric]] by auto
    ultimately have "s j l / 3 + n j l $ 3 = 0" unfolding True by (simp del: of_real_add of_real_divide)
    hence "n j l $ 3 = - (s j l / 3)" "n l i $ 3 = - (s l i / 3)" using True unfolding c'_def by linarith+
    hence "tri_m s n i j l = - s l i" "tri_m s n j l i = - s j l" unfolding m by simp_all
    hence "E l = 0" using L[OF l] unfolding E_def by (simp add: power2_eq_square)
    thus ?thesis using True by simp
  next
    case False
    from eq[OF l False] have k: "\<kappa> l * \<kappa> l = 1" and s2: "s l i = \<kappa> l * s j l" and n2: "n l i = \<kappa> l *\<^sub>R n j l" by blast+
    have m3: "\<kappa> l * tri_m s n l i j = 1"
    proof -
      have "tri_m s n l i j = \<kappa> l * (3 * (n j l \<bullet> n j l) - (s j l)\<^sup>2 / 3)"
        unfolding tri_m_def triple_m_def n2 s2 by (simp add: power2_eq_square algebra_simps)
      also have "\<dots> = \<kappa> l" unfolding plane_dataD(5)[OF D l(2)[symmetric]] by simp
      finally show ?thesis using k by simp
    qed
    have n23: "n l i $ 3 = \<kappa> l * n j l $ 3" unfolding n2 by simp
    have k': "\<kappa> l * (\<kappa> l * x) = x" for x unfolding mult.assoc[symmetric] k by simp
    have Lz: "s j l * (2 * n j l $ 3 - s j l / 3 - s j l) = 0"
    proof -
      have "s l i * tri_m s n i j l = (\<kappa> l * \<kappa> l) * (s j l * tri_m s n j l i)" unfolding m n23 s2 by algebra
      moreover have "2 * \<kappa> l * (s l i * s j l) = 2 * (\<kappa> l * \<kappa> l) * (s j l * s j l)" unfolding s2 by algebra
      ultimately have "2 * (s j l * tri_m s n j l i) - 2 * (s j l * s j l) = 0"
        using L[OF l] unfolding k m3 by linarith
      hence "2 * (s j l * (tri_m s n j l i - s j l)) = 0" by (simp only: right_diff_distrib)
      thus ?thesis unfolding m by simp
    qed
    have E': "E l = - 4 * (s j l)\<^sup>2"
      unfolding E_def m3 s2 using k by (simp add: power2_eq_square mult_ac k')
    have cc: "(c' l)\<^sup>2 = (s j l / 3 + n j l $ 3)\<^sup>2"
    proof -
      have "c' l = \<kappa> l * (s j l / 3 + n j l $ 3)" unfolding c'_def n23 s2 by (simp add: algebra_simps)
      hence "(c' l)\<^sup>2 = (\<kappa> l * \<kappa> l) * (s j l / 3 + n j l $ 3)\<^sup>2" by (simp only: power2_eq_square mult_ac)
      thus ?thesis unfolding k by simp
    qed
    show ?thesis
    proof (cases "s j l = 0")
      case True
      hence "E l = 0" unfolding E' by simp
      moreover have "(c' l)\<^sup>2 > 0" using False by simp
      ultimately show ?thesis by simp
    next
      case s: False
      hence n1: "n j l $ 3 = 2 / 3 * s j l" using Lz by simp
      have "E l + 4 * (c' l)\<^sup>2 = 0" unfolding E' cc n1 by (simp add: power2_eq_square)
      moreover have "\<kappa> l \<noteq> 0" using k by auto
      ultimately show ?thesis using s unfolding s2 n23 n1 by simp
    qed
  qed
  have S1: "(\<Sum>l\<in>?K. (c' l)\<^sup>2) = 2"
  proof -
    have "(\<Sum>k\<in>UNIV. (adj (V i) ** V k) $ 1 $ 1 * cnj ((adj (V i) ** V k) $ 1 $ 1)) = 4"
      unfolding contraction_two[OF M'(1)] plane_frameD(1)[OF M'(1)] M'(3) by (simp add: mat_def)
    moreover have "(\<Sum>k\<in>?K. (adj (V i) ** V k) $ 1 $ 1 * cnj ((adj (V i) ** V k) $ 1 $ 1)) = (\<Sum>k\<in>?K. of_real ((c' k)\<^sup>2))"
      by (rule sum.cong[OF refl]) (simp add: c1 power2_eq_square)
    moreover have "(adj (V i) ** V i) $ 1 $ 1 = 1" unfolding plane_frameD(1)[OF M'(1)] by (simp add: mat_def)
    moreover have "(adj (V i) ** V j) $ 1 $ 1 = 1"
      unfolding plane_dataD(6)[OF D ij] M'(6,7) M'(8)[OF ij[symmetric]] by (simp add: pauli_mat_entries complex_eq_iff)
    ultimately have "complex_of_real (\<Sum>l\<in>?K. (c' l)\<^sup>2) = of_real 2" unfolding sum_split_two[OF ij] by simp
    thus ?thesis unfolding of_real_eq_iff .
  qed
  have S2: "(\<Sum>l\<in>?K. E l) = - 8"
  proof -
    note TS = triple_sums[OF M'(1) D M'(3) ij, folded \<kappa>_def, unfolded M'(6)]
    have K': "UNIV - {j, i} = ?K" by blast
    have "(\<Sum>l\<in>?K. s l j * s l j) = 9 - (s j i)\<^sup>2" by (rule triple_sums(13)[OF M'(1) D M'(3) ij[symmetric], unfolded K'])
    also have "(\<Sum>l\<in>?K. s l j * s l j) = (\<Sum>l\<in>?K. s j l * s j l)"
      by (rule sum.cong[OF refl]) (use plane_dataD(3)[OF D] in auto)
    finally have s1: "(\<Sum>l\<in>?K. s j l * s j l) = 8" unfolding plane_dataD(3)[OF D ij] M'(6) by simp
    have "(\<Sum>l\<in>?K. E l) = real (card ?K) - (\<Sum>l\<in>?K. \<kappa> l * tri_m s n l i j) - (\<Sum>l\<in>?K. s j l * s j l) - (\<Sum>l\<in>?K. s l i * s l i)
        - 2 * (\<Sum>l\<in>?K. \<kappa> l * (s l i * s j l))"
      unfolding E_def sum_subtractf sum_distrib_left by (simp add: power2_eq_square mult.assoc)
    also have "\<dots> = - 8" unfolding TS s1 card_minus_two[OF ij] M'(4) by simp
    finally show ?thesis .
  qed
  have "(\<Sum>l\<in>?K. E l + 4 * (c' l)\<^sup>2) = 0" unfolding sum.distrib sum_distrib_left[symmetric] S1 S2 by simp
  hence "\<forall>l\<in>?K. E l + 4 * (c' l)\<^sup>2 = 0" using A by (subst (asm) sum_nonneg_eq_0_iff) auto
  hence Z: "E l + 4 * (c' l)\<^sup>2 = 0" using l by blast
  have cl: "c' l \<noteq> 0" using c unfolding c1[OF l(1)] by simp
  show "s l i \<noteq> 0" "n l i $ 3 = 2 / 3 * s l i" using A[OF l] Z cl by blast+
  from eq[OF l cl] have k: "\<kappa> l * \<kappa> l = 1" and e: "e j l = of_real (\<kappa> l)" and s2: "s l i = \<kappa> l * s j l" and n2: "n l i = \<kappa> l *\<^sub>R n j l" by blast+
  show "(adj (V j) ** V l) $ \<alpha> $ \<beta> = (adj (V i) ** V l) $ \<alpha> $ \<beta>"
    unfolding Dl[OF l(1)] plane_dataD(6)[OF D l(2)[symmetric]] e s2 n2
    using exhaust_2[of \<alpha>] exhaust_2[of \<beta>] by (elim disjE) (simp_all add: pauli_mat_entries complex_eq_iff algebra_simps)
qed

end

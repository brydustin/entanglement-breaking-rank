theory Three_Systems
  imports Unitary_And_Line
begin

section \<open>Three systems determine all of them on $M_3$\<close>

lemma parallel_phase:
  assumes D: "diagonal_system A e f" and k: "\<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = k * cinner (f j) (M *v e j)"
  shows "cnj k * k = 1"
proof -
  note ch = diagonal_systemD(1)[OF D] and im = diagonal_systemD(4)[OF D]
  note oe = orthonormalD[OF diagonal_systemD(2)[OF D]] and ff = orthonormalD[OF diagonal_systemD(3)[OF D]]
  have n: "(\<Sum>a\<in>UNIV. cnj (cinner (f p) (A a *v e p)) * cinner (f p) (A a *v e p)) = 1" for p
  proof -
    have "cinner (A a *v e p) (A a *v e p) = cnj (cinner (f p) (A a *v e p)) * cinner (f p) (A a *v e p)" for a
      using im[OF kraus_in_space, of a p] ff[of p p] by (metis cinner_scale_left mult.commute)
    thus ?thesis using channel_columns[OF ch, of "e p" "e p"] oe[of p p] by simp
  qed
  have "1 = (\<Sum>a\<in>UNIV. cnj (cinner (f i) (A a *v e i)) * cinner (f i) (A a *v e i))" using n[of i] by simp
  also have "\<dots> = cnj k * k * (\<Sum>a\<in>UNIV. cnj (cinner (f j) (A a *v e j)) * cinner (f j) (A a *v e j))"
    unfolding sum_distrib_left by (intro sum.cong refl) (simp add: bspec[OF k kraus_in_space] mult_ac)
  finally show ?thesis unfolding n by simp
qed

lemma independent_functionals_sym:
  assumes D: "diagonal_system A e f" and h: "independent_functionals A e f i j"
  shows "independent_functionals A e f j i"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain k where k: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = k * cinner (f i) (M *v e i)" using parallel_functionals by blast
  have "k \<noteq> 0" using parallel_phase[OF D k] by auto
  moreover obtain M where "M \<in> kraus_space A" "cinner (f i) (M *v e i) = 1" "cinner (f j) (M *v e j) = 0" using h unfolding independent_functionals_def by blast
  ultimately show False using k by auto
qed

lemma parallel_complement:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
    and i: "\<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = a * cinner (f l) (M *v e l)" and j: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)"
  shows "complement A 0 \<subseteq> complement A 1"
proof -
  note ch = diagonal_systemD(1)[OF D]
  have ab: "cnj a * a = 1" "cnj b * b = 1" using parallel_phase[OF D i] parallel_phase[OF D j] by blast+
  show ?thesis
  proof
    fix W assume "W \<in> complement A 0"
    hence "trace (mat 1 ** W ** adj (mat 1)) = 0" unfolding complement_trace by simp
    hence t: "cinner (e i) (W *v e i) + cinner (e j) (W *v e j) + cinner (e l) (W *v e l) = 0"
      unfolding trace_sum[OF diagonal_systemD(2)[OF D]] sum_three[OF h] using h by (simp add: orthonormalD[OF diagonal_systemD(2)[OF D]])
    have "(\<Sum>p\<in>UNIV. cinner (e p) (W *v e p) * cinner (f p) (M *v e p) * cnj (cinner (f p) (N *v e p))) = 0"
      if MN: "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
    proof -
      have "(\<Sum>p\<in>UNIV. cinner (e p) (W *v e p) * cinner (f p) (M *v e p) * cnj (cinner (f p) (N *v e p)))
          = (cinner (e i) (W *v e i) * (cnj a * a) + cinner (e j) (W *v e j) * (cnj b * b) + cinner (e l) (W *v e l)) * (cinner (f l) (M *v e l) * cnj (cinner (f l) (N *v e l)))"
        unfolding sum_three[OF h] bspec[OF i MN(1)] bspec[OF i MN(2)] bspec[OF j MN(1)] bspec[OF j MN(2)] by (simp add: algebra_simps)
      thus ?thesis unfolding ab using t by simp
    qed
    thus "W \<in> complement A 1" unfolding diagonal_first[OF D] by blast
  qed
qed

lemma parallel_diagonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
    and i: "\<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = a * cinner (f l) (M *v e l)" and j: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)"
  shows "complement A 2 = complement A 1"
proof -
  from power_step[OF parallel_complement[OF D h i j]] have "complement A 1 \<subseteq> complement A 2" by (simp only: One_nat_def numeral_2_eq_2)
  thus ?thesis using complement_decreasing[OF diagonal_systemD(1)[OF D], of 1 2] by auto
qed

lemma one_independent_diagonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
    and j: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)" and ind: "independent_functionals A e f i l"
  shows "\<exists>V. unitary_and_line A V (e i)"
proof -
  note ch = diagonal_systemD(1)[OF D] and e = diagonal_systemD(2)[OF D] and f = diagonal_systemD(3)[OF D] and im = diagonal_systemD(4)[OF D]
  note oe = orthonormalD[OF e] and ff = orthonormalD[OF f]
  have b: "cnj b * b = 1" by (rule parallel_phase[OF D j])
  obtain M0 where M0: "M0 \<in> kraus_space A" "cinner (f i) (M0 *v e i) = 1" "cinner (f l) (M0 *v e l) = 0" using ind unfolding independent_functionals_def by blast
  obtain M1 where M1: "M1 \<in> kraus_space A" "cinner (f l) (M1 *v e l) = 1" "cinner (f i) (M1 *v e i) = 0"
    using independent_functionals_sym[OF D ind] unfolding independent_functionals_def by blast
  define V where "V = M0 + M1"
  have V: "V \<in> kraus_space A" unfolding V_def by (intro kraus_space_add M0(1) M1(1))
  have m0: "M0 *v e i = f i" "M0 *v e j = 0" "M0 *v e l = 0"
    using im[OF M0(1), of i] im[OF M0(1), of j] im[OF M0(1), of l] unfolding bspec[OF j M0(1)] M0(2,3) by simp_all
  have m1: "M1 *v e i = 0" "M1 *v e j = b *s f j" "M1 *v e l = f l"
    using im[OF M1(1), of i] im[OF M1(1), of j] im[OF M1(1), of l] unfolding bspec[OF j M1(1)] M1(2,3) by simp_all
  have Ve: "V *v e i = f i" "V *v e j = b *s f j" "V *v e l = f l" unfolding V_def matrix_vector_linear m0 m1 by simp_all
  have same: "M = N" if "M *v e i = N *v e i" "M *v e j = N *v e j" "M *v e l = N *v e l" for M N :: "complex ^ 3 ^ 3"
  proof (rule matrix_eq[THEN iffD2], rule allI)
    fix v show "M *v v = N *v v" by (subst (1 2) orthonormal_expansion[OF e h, of v]) (simp only: matrix_vector_linear that)
  qed
  have L: "M0 = outer (V *v e i) (e i)" by (rule same) (use h in \<open>simp_all add: m0 Ve cinner_outer oe\<close>)
  have iso: "adj V ** V = mat 1"
  proof -
    have g: "cinner (V *v e p) (V *v e q) = cinner (e p) (e q)" for p q
      using three_indices[OF h, of p] three_indices[OF h, of q] h b by (auto simp: Ve ff oe cinner_scale_left cinner_scale_right mult.commute)
    have "adj V ** V - mat 1 = 0"
    proof (rule matrix_zero_entries[OF e])
      fix p q show "cinner (e p) ((adj V ** V - mat 1) *v e q) = 0"
        using g[of p q] by (simp add: matrix_vector_linear cinner_diff matrix_vector_mul_assoc[symmetric] cinner_adj_right)
    qed
    thus ?thesis by simp
  qed
  hence iso': "V ** adj V = mat 1" using matrix_left_right_inverse by blast
  have "\<exists>a b. A a' = mscale a V + mscale b (outer (V *v e i) (e i))" for a'
  proof -
    let ?c = "cinner (f i) (A a' *v e i)" and ?g = "cinner (f l) (A a' *v e l)"
    note im' = im[OF kraus_in_space, of a']
    have "A a' = mscale ?g V + mscale (?c - ?g) (outer (V *v e i) (e i))"
    proof (rule same)
      show "A a' *v e i = (mscale ?g V + mscale (?c - ?g) (outer (V *v e i) (e i))) *v e i"
        by (subst im') (simp add: matrix_vector_linear cinner_outer oe Ve vec_eq_iff algebra_simps)
      show "A a' *v e j = (mscale ?g V + mscale (?c - ?g) (outer (V *v e i) (e i))) *v e j"
        by (subst im', subst bspec[OF j kraus_in_space]) (use h in \<open>simp add: matrix_vector_linear cinner_outer oe Ve vec_eq_iff mult_ac\<close>)
      show "A a' *v e l = (mscale ?g V + mscale (?c - ?g) (outer (V *v e i) (e i))) *v e l"
        by (subst im') (use h in \<open>simp add: matrix_vector_linear cinner_outer oe Ve\<close>)
    qed
    thus ?thesis by blast
  qed
  thus ?thesis unfolding unitary_and_line_def using ch oe[of i i] iso iso' V M0(1)[unfolded L] by (intro exI[of _ V]) simp
qed

theorem diagonal_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2 \<or> (\<exists>V x. unitary_and_line A V x)"
proof (cases "\<forall>i j. i \<noteq> j \<longrightarrow> independent_functionals A e f i j")
  case True thus ?thesis using independent_diagonal[OF D _ d] by blast
next
  case False
  then obtain j l where jl: "j \<noteq> l" "\<not> independent_functionals A e f j l" by blast
  from parallel_functionals[OF jl(2)] obtain b where b: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)" by blast
  obtain i where i: "j \<noteq> i" "l \<noteq> i" using third_index[OF jl(1)] by blast
  show ?thesis
  proof (cases "independent_functionals A e f i l")
    case True
    from one_independent_diagonal[OF D i(1)[symmetric] i(2)[symmetric] jl(1) b this] show ?thesis by blast
  next
    case False
    from parallel_functionals[OF this] obtain a where "\<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = a * cinner (f l) (M *v e l)" by blast
    from parallel_diagonal[OF D i(1)[symmetric] i(2)[symmetric] jl(1) this b] show ?thesis by blast
  qed
qed

lemma complement_zero: "complement A k = {0} \<longleftrightarrow> power_system A k = UNIV" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof
  assume z: "complement A k = {0}"
  have "mspace.dim ({0} :: (complex ^ 'd ^ 'd) set) = 0" by (simp add: mspace.dim_eq_0)
  hence "mspace.dim (power_system A k) = CARD('d) * CARD('d)" using dim_perp[OF subspace_power_system, of A k] unfolding z by simp
  thus "power_system A k = UNIV" by (intro mspace.subspace_dim_equal[OF subspace_power_system mspace.subspace_UNIV subset_UNIV]) (simp only: dim_matrices)
next
  assume "power_system A k = UNIV"
  hence "W = 0" if "W \<in> complement A k" for W using that hs_self_zero[of W] unfolding perp_def by blast
  thus "complement A k = {0}" using mspace.subspace_0[OF subspace_perp] by blast
qed

lemma complement_eq: "complement A j = complement A k \<longleftrightarrow> power_system A j = power_system A k"
  by (rule perp_eq_iff[OF subspace_power_system subspace_power_system])

theorem three_systems_form:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and n: "power_system A 1 \<noteq> power_system A 2" "power_system A 2 \<noteq> power_system A 3" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "\<exists>V x. unitary_and_line A V x"
proof -
  have n': "complement A 2 \<noteq> complement A 1" "complement A 3 \<noteq> complement A 2" unfolding complement_eq using n(1)[symmetric] n(2)[symmetric] .
  show ?thesis
  proof (cases "reducible A")
    case False
    have "complement A 2 \<noteq> {0}"
    proof
      assume "complement A 2 = {0}"
      hence "complement A 3 \<subseteq> {0}" using complement_decreasing[OF ch, of 2 3] by simp
      thus False using dim_zero[OF d] by blast
    qed
    hence "active A" unfolding active_def using ch False n'(1) by blast
    from irreducible_systems[OF this d] show ?thesis using n'(2) by blast
  next
    case True
    from reducible_splits[OF ch True] obtain x where s: "splits A x" by blast
    show ?thesis
    proof (cases "rigid A x")
      case True thus ?thesis using rigid_powers[OF s True d] n' by blast
    next
      case False
      from not_rigid_diagonal[OF s this] obtain e f where "diagonal_system A e f" by blast
      from diagonal_powers[OF this d] show ?thesis using n' by blast
    qed
  qed
qed

lemma codimension_at_most_one:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and d: "mspace.dim (complement A 3) \<le> 1"
  shows "power_system A 4 = UNIV"
proof (rule ccontr)
  assume four: "power_system A 4 \<noteq> UNIV"
  from d have "mspace.dim (complement A 3) = 0 \<or> mspace.dim (complement A 3) = 1" by linarith
  thus False
  proof
    assume "mspace.dim (complement A 3) = 0"
    hence "complement A 3 \<subseteq> {0}" by (simp only: mspace.dim_eq_0)
    moreover have "complement A 4 \<subseteq> complement A 3" by (rule complement_decreasing[OF ch]) simp
    ultimately have "complement A 4 = {0}" using mspace.subspace_0[OF subspace_perp, of "power_system A 4"] by blast
    thus False using four unfolding complement_zero by blast
  next
    assume "mspace.dim (complement A 3) = 1"
    hence "mspace.dim (power_system A 3) = CARD(3) * CARD(3) - 1" using dim_perp[OF subspace_power_system, of A 3] by simp
    from codimension_one_step[OF ch this] show False using four by simp
  qed
qed

text \<open>If $S_1$, $S_2$, and $S_3$ are different, then $S_4=M_3$.\<close>

theorem three_different_systems:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and n: "power_system A 1 \<noteq> power_system A 2" "power_system A 2 \<noteq> power_system A 3"
  shows "power_system A 4 = UNIV"
proof (cases "2 \<le> mspace.dim (complement A 3)")
  case True
  from three_systems_form[OF ch n True] obtain V x where "unitary_and_line A V x" by blast
  from unitary_and_line_powers[OF this True] show ?thesis unfolding complement_eq complement_zero using n(1)[symmetric] n(2)[symmetric] by blast
next
  case False
  thus ?thesis by (intro codimension_at_most_one[OF ch]) simp
qed

text \<open>If in addition $\dim S_1\ge3$, then $\dim S_3\ge8$.\<close>

lemma hs_outer_left: "hs (outer u v) W = cinner u (W *v v)" for W :: "complex ^ 'd::finite ^ 'd"
  using hs_commute[of "outer u v" W] cinner_commute[of u "W *v v"] unfolding hs_outer_general by metis

lemma span_from_complement: "complement A k = perp S \<Longrightarrow> power_system A k = mspace.span S"
  using perp_perp[OF subspace_power_system, of A k] perp_perp[OF mspace.subspace_span, of S] unfolding perp_span by metis

lemma unitary_and_line_dim:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x"
  shows "mspace.dim (power_system A 1) \<le> 2"
proof -
  have "complement A 1 = perp {mat 1, outer x x}" unfolding set_eq_iff unitary_and_line_first[OF K] by (simp add: perp_def hs_one hs_outer_left)
  from span_from_complement[OF this] have "power_system A 1 = mspace.span {mat 1, outer x x}" .
  hence "mspace.dim (power_system A 1) \<le> card {mat 1, outer x x}" by (intro mspace.dim_le_card) simp_all
  also have "\<dots> \<le> 2" by (simp add: card_insert_if)
  finally show ?thesis .
qed

theorem third_system_dimension:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and n: "power_system A 1 \<noteq> power_system A 2" "power_system A 2 \<noteq> power_system A 3" and d: "3 \<le> mspace.dim (power_system A 1)"
  shows "8 \<le> mspace.dim (power_system A 3)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence "2 \<le> mspace.dim (complement A 3)" using dim_perp[OF subspace_power_system, of A 3] by simp
  from three_systems_form[OF ch n this] unitary_and_line_dim d show False by fastforce
qed

end

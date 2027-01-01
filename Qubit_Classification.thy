theory Qubit_Classification
  imports Qubit_Systems Dimension_Four_Powers
begin

section \<open>The classification of qubit channels\<close>

lemma products_in_first_system: "adj (A i) ** A j \<in> power_system A 1"
proof -
  have "power_system A 1 = operator_system A" using operator_system_power[where A = A and B = A and k = 1] by simp
  moreover have "products A (i, j) \<in> operator_system A" unfolding operator_system_def by (intro mspace.span_base rangeI)
  ultimately show ?thesis by (simp add: products_def)
qed

lemma power_system_Suc_generated_one: "power_system A (Suc 0) = mspace.span {adj (A i) ** mat 1 ** A j |i j. True}"
proof -
  have "power_system A (Suc 0) = mspace.span {adj (A i) ** X ** A j |i j X. X \<in> {mat 1}}" by (rule power_system_Suc_generated) simp
  thus ?thesis by simp
qed

text \<open>The operator system is $\mathbb CI$ only for unitary conjugations.\<close>

theorem scalar_system_iff:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A"
  shows "power_system A 1 = mspace.span {mat 1} \<longleftrightarrow> (\<exists>V c. adj V ** V = mat 1 \<and> (\<forall>i. A i = mscale (c i) V))"
proof
  assume S: "power_system A 1 = mspace.span {mat 1}"
  have "\<exists>c. adj (A i) ** A j = mscale c (mat 1)" for i j
    using products_in_first_system[of A i j] unfolding S mspace.span_singleton by blast
  then obtain c where c: "\<And>i j. adj (A i) ** A j = mscale (c i j) (mat 1)" by metis
  have "\<exists>i. A i \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "(mat 1 :: complex ^ 'd ^ 'd) = 0" using ch by (simp add: channel_def)
    hence "(mat 1 :: complex ^ 'd ^ 'd) $ i $ i = 0" for i by simp
    thus False by (simp add: mat_def)
  qed
  then obtain i where i: "A i \<noteq> 0" by blast
  obtain z :: 'd where True by blast
  define r where "r = (\<Sum>k\<in>UNIV. (cmod (A i $ k $ z))\<^sup>2)"
  have cr: "c i i = of_real r"
  proof -
    have "c i i = (adj (A i) ** A i) $ z $ z" unfolding c by (simp add: mat_def)
    also have "\<dots> = (\<Sum>k\<in>UNIV. of_real ((cmod (A i $ k $ z))\<^sup>2))"
      unfolding matrix_matrix_mult_def adj_def vec_lambda_beta by (intro sum.cong refl) (simp only: complex_norm_square mult.commute)
    finally show ?thesis unfolding r_def of_real_sum .
  qed
  have "c i i \<noteq> 0"
  proof
    assume "c i i = 0"
    hence "adj (A i) ** A i = 0" unfolding c by (simp add: vec_eq_iff)
    thus False using i adj_mult_self_zero by blast
  qed
  hence "r \<noteq> 0" using cr by (auto simp del: of_real_sum)
  moreover have "r \<ge> 0" unfolding r_def by (intro sum_nonneg) simp
  ultimately have r: "r > 0" by linarith
  define s where "s = complex_of_real (1 / sqrt r)"
  have s2: "s * (s * of_real r) = 1" using r unfolding s_def of_real_mult[symmetric] by (simp add: field_simps flip: of_real_mult)
  define V where "V = mscale s (A i)"
  have cs: "cnj s = s" by (simp add: s_def)
  have V: "adj V ** V = mat 1" unfolding V_def mult_mscale c cr cs using s2 by (simp add: vec_eq_iff)
  hence V': "V ** adj V = mat 1" by (simp only: matrix_left_right_inverse)
  have "A j = mscale (s * c i j) V" for j
  proof -
    have "A j = V ** (adj V ** A j)" by (simp add: matrix_mul_assoc V')
    also have "adj V ** A j = mscale (s * c i j) (mat 1)" unfolding V_def mult_mscale c cs by (simp add: vec_eq_iff)
    finally show ?thesis by (simp add: mult_mscale)
  qed
  thus "\<exists>V c. adj V ** V = mat 1 \<and> (\<forall>i. A i = mscale (c i) V)" using V by (intro exI[of _ V] exI[of _ "\<lambda>j. s * c i j"]) simp
next
  assume "\<exists>V c. adj V ** V = mat 1 \<and> (\<forall>i. A i = mscale (c i) V)"
  then obtain V c where V: "adj V ** V = mat 1" "\<And>i. A i = mscale (c i) V" by blast
  have "adj (A i) ** mat 1 ** A j \<in> mspace.span {mat 1}" for i j
    unfolding V(2) by (simp add: mult_mscale V(1) mspace.span_scale mspace.span_base)
  hence "power_system A (Suc 0) \<subseteq> mspace.span {mat 1}"
    unfolding power_system_Suc_generated_one by (intro mspace.span_minimal mspace.subspace_span) blast
  thus "power_system A 1 = mspace.span {mat 1}" using power_system_Suc[OF ch, of 0] by auto
qed

corollary scalar_system_powers:
  assumes "channel A" "power_system A 1 = mspace.span {mat 1}"
  shows "power_system A k = mspace.span {mat 1}"
  using power_system_constant[of A 0 k] assms(2) by simp


subsection \<open>Systems of dimension two\<close>

lemma span_pair_iff: "X \<in> mspace.span {K, L} \<longleftrightarrow> (\<exists>p q. X = mscale p K + mscale q L)" for X K L :: "complex ^ 'd::finite ^ 'd"
proof
  assume "X \<in> mspace.span {K, L}"
  then obtain p where "X - mscale p K \<in> mspace.span {L}" using mspace.span_breakdown_eq by blast
  then obtain q where "X - mscale p K = mscale q L" unfolding mspace.span_singleton by blast
  hence "X = mscale p K + mscale q L" by (simp add: algebra_simps)
  thus "\<exists>p q. X = mscale p K + mscale q L" by blast
next
  assume "\<exists>p q. X = mscale p K + mscale q L"
  thus "X \<in> mspace.span {K, L}" by (auto intro!: mspace.span_add mspace.span_scale intro: mspace.span_base)
qed

lemma two_dimensional_system:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 2 ^ 2"
  assumes ch: "channel A" and two: "mspace.dim (power_system A 1) = 2"
  shows "\<exists>a b. orthonormal_pair a b \<and> power_system A 1 = mspace.span {outer a a, outer b b}"
proof -
  let ?S = "power_system A 1"
  have sub: "mspace.subspace ?S" by (rule subspace_power_system)
  note add = mspace.subspace_add[OF sub] and sc = mspace.subspace_scale[OF sub]
  have "\<not> ?S \<subseteq> mspace.span {mat 1}"
  proof
    assume "?S \<subseteq> mspace.span {mat 1}"
    hence "mspace.dim ?S \<le> card {mat 1 :: complex ^ 2 ^ 2}" by (rule mspace.dim_le_card) simp
    thus False using two by simp
  qed
  then obtain M where M: "M \<in> ?S" "M \<notin> mspace.span {mat 1}" by blast
  have M': "adj M \<in> ?S" by (rule power_system_adj[OF M(1)])
  let ?H = "M + adj M" and ?K = "mscale \<i> M + mscale (- \<i>) (adj M)"
  have HK: "?H \<in> ?S" "?K \<in> ?S" by (intro add sc M(1) M')+
  have h: "adj ?H = ?H" "adj ?K = ?K" unfolding adj_add mult_mscale adj_adj by (simp_all add: vec_eq_iff)
  have "M = mscale (1 / 2) ?H + mscale (- \<i> / 2) ?K" by (simp add: vec_eq_iff algebra_simps)
  hence "\<not> (?H \<in> mspace.span {mat 1} \<and> ?K \<in> mspace.span {mat 1})" using M(2) by (metis mspace.span_add mspace.span_scale)
  then obtain H where H: "H \<in> ?S" "adj H = H" "H \<notin> mspace.span {mat 1}" using HK h by metis
  obtain a b l m where ab: "orthonormal_pair a b" and Hab: "H = mscale l (outer a a) + mscale m (outer b b)" using hermitian_pair[OF H(2)] by blast
  note o = orthonormal_pairD[OF ab]
  have one: "mat 1 \<in> ?S" by (rule one_in_power_system[OF ch])
  have lm: "l \<noteq> m"
  proof
    assume "l = m"
    hence "H = mscale l (mat 1)" unfolding Hab outer_sum[OF ab, symmetric] by (simp add: vec_eq_iff algebra_simps)
    thus False using H(3) by (simp add: mspace.span_scale mspace.span_base)
  qed
  have "H + mscale (- m) (mat 1) = mscale (l - m) (outer a a)"
    unfolding Hab outer_sum[OF ab, symmetric] by (simp add: vec_eq_iff algebra_simps)
  hence "outer a a = mscale (1 / (l - m)) (H + mscale (- m) (mat 1))" using lm by (simp add: vec_eq_iff)
  hence aS: "outer a a \<in> ?S" using add sc H(1) one by metis
  have "outer b b = mat 1 + mscale (- 1) (outer a a)" unfolding outer_sum[OF ab, symmetric] by (simp add: vec_eq_iff)
  hence bS: "outer b b \<in> ?S" using add sc aS one by metis
  have v: "outer a a *v a = a" "outer b b *v a = 0" "outer b b *v b = b" using o by (simp_all add: cinner_outer)
  have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using o by auto
  have "outer a a \<notin> mspace.span {outer b b}"
  proof
    assume "outer a a \<in> mspace.span {outer b b}"
    then obtain c where "outer a a = mscale c (outer b b)" unfolding mspace.span_singleton by blast
    hence "a = c *s (outer b b *v a)" using v(1) mscale_vector by metis
    thus False using v(2) a0 by simp
  qed
  moreover have bn: "outer b b \<noteq> 0" using v(3) b0 by auto
  ultimately have i: "mspace.independent {outer a a, outer b b}" "outer a a \<noteq> outer b b"
    by (simp_all add: mspace.independent_insert mspace.span_base) (metis mspace.span_base insertI1)
  have le: "mspace.span {outer a a, outer b b} \<subseteq> ?S" using aS bS sub by (intro mspace.span_minimal) simp_all
  have "mspace.dim (mspace.span {outer a a, outer b b}) = 2" using i by (simp add: mspace.dim_eq_card_independent)
  hence "mspace.span {outer a a, outer b b} = ?S" using two by (intro mspace.subspace_dim_equal[OF mspace.subspace_span sub le]) simp
  thus ?thesis using ab by blast
qed

definition permutes_basis :: "complex ^ 2 ^ 2 \<Rightarrow> complex ^ 2 \<Rightarrow> complex ^ 2 \<Rightarrow> bool" where
  "permutes_basis V a b \<longleftrightarrow> (\<exists>p q. V *v a = p *s a \<and> V *v b = q *s b \<or> V *v a = p *s b \<and> V *v b = q *s a)"

lemma unit_image:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and a: "cinner a a = 1"
  shows "\<exists>i. \<exists>r::real. r \<noteq> 0 \<and> cinner (r *\<^sub>R (A i *v a)) (r *\<^sub>R (A i *v a)) = 1"
proof -
  have "\<exists>i. A i *v a \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    thus False using channel_columns[OF ch, of a a] a by simp
  qed
  thus ?thesis using unit_multiple by blast
qed

theorem qubit_two_dimensional:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 2 ^ 2"
  assumes ch: "channel A" and two: "mspace.dim (power_system A 1) = 2"
  shows "\<exists>a b V \<alpha> \<beta>. orthonormal_pair a b \<and> adj V ** V = mat 1 \<and>
    (\<forall>i. A i = V ** (mscale (\<alpha> i) (outer a a) + mscale (\<beta> i) (outer b b))) \<and>
    power_system A 1 = mspace.span {outer a a, outer b b} \<and>
    (permutes_basis V a b \<longrightarrow> (\<forall>k\<ge>1. power_system A k = power_system A 1)) \<and>
    (\<not> permutes_basis V a b \<longrightarrow> (\<forall>k\<ge>2. power_system A k = UNIV))"
proof -
  obtain a b where ab: "orthonormal_pair a b" and S: "power_system A 1 = mspace.span {outer a a, outer b b}" using two_dimensional_system[OF ch two] by blast
  note o = orthonormal_pairD[OF ab]
  have off: "cinner a (X *v b) = 0" if "X \<in> power_system A 1" for X
    using that o unfolding S span_pair_iff by (auto simp: matrix_vector_mult_add_rdistrib mscale_vector cinner_outer cinner_plus cinner_scale_right)
  have orth: "cinner (A i *v a) (A j *v b) = 0" for i j
    using off[OF products_in_first_system[of A i j]] cinner_adj_left[of "adj (A i)" a "A j *v b"] by (simp add: matrix_vector_mul_assoc)
  obtain i0 and r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R (A i0 *v a)) (r *\<^sub>R (A i0 *v a)) = 1" using unit_image[OF ch o(1)] by blast
  obtain j0 and s :: real where s: "s \<noteq> 0" "cinner (s *\<^sub>R (A j0 *v b)) (s *\<^sub>R (A j0 *v b)) = 1" using unit_image[OF ch o(2)] by blast
  define v w where "v = r *\<^sub>R (A i0 *v a)" and "w = s *\<^sub>R (A j0 *v b)"
  have vw: "orthonormal_pair v w" using r s orth[of i0 j0] by (simp add: orthonormal_pair_def v_def w_def cinner_scaled)
  note p = orthonormal_pairD[OF vw]
  define \<alpha> \<beta> where "\<alpha> i = cinner v (A i *v a)" and "\<beta> i = cinner w (A i *v b)" for i
  have Aa: "A i *v a = \<alpha> i *s v" for i
  proof -
    have "cinner w (A i *v a) = 0" using cinner_zero_flip[OF orth[of i j0]] by (simp add: w_def cinner_scaled)
    thus ?thesis using pair_expansion[OF vw, of "A i *v a"] by (simp add: \<alpha>_def)
  qed
  have Ab: "A i *v b = \<beta> i *s w" for i
  proof -
    have "cinner v (A i *v b) = 0" using orth[of i0 i] by (simp add: v_def cinner_scaled)
    thus ?thesis using pair_expansion[OF vw, of "A i *v b"] by (simp add: \<beta>_def)
  qed
  have nz: "\<alpha> i0 \<noteq> 0" "\<beta> j0 \<noteq> 0" using r(2) s(2) Aa[of i0] Ab[of j0] by auto
  define V where "V = outer v a + outer w b"
  have Va: "V *v a = v" and Vb: "V *v b = w" using o by (simp_all add: V_def matrix_vector_mult_add_rdistrib cinner_outer)
  have V: "adj V ** V = mat 1" using p by (simp add: V_def adj_add adj_outer mult_add outer_mult_outer outer_sum[OF ab, symmetric] vec_eq_iff)
  have "A i = V ** (mscale (\<alpha> i) (outer a a) + mscale (\<beta> i) (outer b b))" for i
  proof -
    have "A i = A i ** (outer a a + outer b b)" unfolding outer_sum[OF ab] by simp
    also have "\<dots> = mscale (\<alpha> i) (outer v a) + mscale (\<beta> i) (outer w b)" unfolding mult_add matrix_outer Aa Ab outer_plus ..
    also have "\<dots> = V ** (mscale (\<alpha> i) (outer a a) + mscale (\<beta> i) (outer b b))" unfolding mult_add mult_mscale matrix_outer Va Vb ..
    finally show ?thesis .
  qed
  moreover have next_entry: "cinner a ((adj (A i) ** outer e e ** A j) *v b) = cnj (\<alpha> i) * \<beta> j * (cinner v e * cinner e w)" for i j e
  proof -
    have "cinner a ((adj (A i) ** outer e e ** A j) *v b) = cinner (A i *v a) (outer e e *v (A j *v b))"
      using cinner_adj_left[of "adj (A i)" a "outer e e *v (A j *v b)"] by (simp add: matrix_vector_mul_assoc matrix_mul_assoc)
    thus ?thesis unfolding Aa Ab matrix_vector_scale cinner_outer cinner_scale_left cinner_scale_right by (simp only: mult_ac)
  qed
  have n2: "2 = Suc (1 :: nat)" by simp
  have dich: "power_system A 2 = power_system A 1 \<or> power_system A 2 = UNIV"
  proof -
    have le: "power_system A 1 \<subseteq> power_system A 2" by (rule power_system_mono[OF ch]) simp
    have "mspace.dim (power_system A 1) \<le> mspace.dim (power_system A 2)" by (rule mspace.dim_subset[OF le])
    hence "mspace.dim (power_system A 2) = 2 \<or> mspace.dim (power_system A 2) = 4" using two qubit_system_dimension(2)[OF ch] by auto
    thus ?thesis
    proof
      assume "mspace.dim (power_system A 2) = 2"
      hence "power_system A 1 = power_system A 2" using two by (intro mspace.subspace_dim_equal[OF subspace_power_system subspace_power_system le]) simp
      thus ?thesis by simp
    next
      assume d: "mspace.dim (power_system A 2) = 4"
      have "power_system A 2 = UNIV"
        by (rule mspace.subspace_dim_equal[OF subspace_power_system mspace.subspace_UNIV subset_UNIV]) (simp only: dim_matrices d, simp)
      thus ?thesis ..
    qed
  qed
  have "power_system A k = power_system A 1" if P: "permutes_basis V a b" and k: "1 \<le> k" for k
  proof -
    have z: "cinner v e * cinner e w = 0" if "e = a \<or> e = b" for e
      using P that o unfolding permutes_basis_def Va Vb by (auto simp: cinner_scale_left cinner_scale_right)
    have "power_system A (Suc 1) = mspace.span {adj (A i) ** X ** A j |i j X. X \<in> {outer a a, outer b b}}"
      by (rule power_system_Suc_generated[OF S])
    moreover have "cinner a (X *v b) = 0" if "X \<in> mspace.span {adj (A i) ** X ** A j |i j X. X \<in> {outer a a, outer b b}}" for X
      using that
    proof (induction rule: mspace.span_induct_alt)
      case (step c X Y)
      then obtain i j e where "X = adj (A i) ** outer e e ** A j" "e = a \<or> e = b" by blast
      hence "cinner a (X *v b) = 0" using z by (simp only: next_entry mult_zero_right)
      thus ?case using step by (simp add: matrix_vector_mult_add_rdistrib mscale_vector cinner_plus cinner_scale_right)
    qed simp
    moreover have "cinner a (outer a b *v b) \<noteq> 0" using o by (simp add: cinner_outer cinner_scale_right)
    ultimately have "power_system A 2 \<noteq> UNIV" unfolding n2 by blast
    hence "power_system A 1 = power_system A (Suc 1)" using dich unfolding n2 by simp
    from power_system_constant[OF this, of "k - 1"] show ?thesis using k by simp
  qed
  moreover have "power_system A k = UNIV" if P: "\<not> permutes_basis V a b" and k: "2 \<le> k" for k
  proof -
    have "power_system A 2 \<noteq> power_system A 1"
    proof
      assume e: "power_system A 2 = power_system A 1"
      have "outer a a \<in> power_system A 1" unfolding S by (simp add: mspace.span_base)
      hence "adj (A i0) ** outer a a ** A j0 \<in> power_system A (Suc 1)" by (rule power_system_sandwich)
      hence "adj (A i0) ** outer a a ** A j0 \<in> power_system A 1" by (simp only: e[unfolded n2])
      from off[OF this] have "cinner v a = 0 \<or> cinner a w = 0" unfolding next_entry using nz by simp
      hence "permutes_basis V a b"
      proof
        assume "cinner v a = 0"
        hence v: "v = cinner b v *s b" using pair_expansion[OF ab, of v] cinner_zero_flip[of v a] by simp
        hence "cinner b v \<noteq> 0" using p(1) by auto
        moreover have "cinner v w = cnj (cinner b v) * cinner b w" by (subst v) (rule cinner_scale_left)
        ultimately have "cinner b w = 0" using p(3) by simp
        hence "w = cinner a w *s a" using pair_expansion[OF ab, of w] by simp
        thus ?thesis unfolding permutes_basis_def Va Vb using v by blast
      next
        assume "cinner a w = 0"
        hence w: "w = cinner b w *s b" using pair_expansion[OF ab, of w] by simp
        hence "cinner b w \<noteq> 0" using p(2) by auto
        moreover have "cinner v w = cinner b w * cinner v b" by (subst w) (rule cinner_scale_right)
        ultimately have "cinner b v = 0" using p(3) cinner_zero_flip[of v b] by simp
        hence "v = cinner a v *s a" using pair_expansion[OF ab, of v] by simp
        thus ?thesis unfolding permutes_basis_def Va Vb using w by blast
      qed
      thus False using P by blast
    qed
    hence "power_system A 2 = UNIV" using dich by blast
    thus ?thesis using power_system_mono[OF ch k] by blast
  qed
  ultimately show ?thesis using ab V S by blast
qed

text \<open>In dimension two the first two systems determine all others.\<close>

corollary qubit_two_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 2 ^ 2" and B :: "'l::finite \<Rightarrow> complex ^ 2 ^ 2"
  assumes "channel A" "channel B" "power_system A 1 = power_system B 1" "power_system A 2 = power_system B 2"
  shows "power_system A k = power_system B k"
proof (rule finite_test_for_powers[OF assms(1,2)])
  fix j assume "1 \<le> j" "j \<le> CARD(2)\<^sup>2 - 2"
  hence "j = 1 \<or> j = 2" by (simp add: power2_eq_square) linarith
  thus "power_system A j = power_system B j" using assms(3,4) by blast
qed

end

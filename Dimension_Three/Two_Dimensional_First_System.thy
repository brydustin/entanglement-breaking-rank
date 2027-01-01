theory Two_Dimensional_First_System
  imports Three_Systems
begin

section \<open>Channels on $M_3$ with $\dim S_1=2$, and the number of powers needed\<close>

subsection \<open>Agreement of all powers\<close>

theorem three_powers_determine_all:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3" and B :: "'l::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes A: "channel A" and B: "channel B"
    and eq: "power_system A 1 = power_system B 1" "power_system A 2 = power_system B 2" "power_system A 3 = power_system B 3"
  shows "power_system A k = power_system B k"
proof -
  have le3: "power_system A j = power_system B j" if j: "j \<le> 3" for j
  proof -
    from j have "j = 0 \<or> j = 1 \<or> j = 2 \<or> j = 3" by linarith
    thus ?thesis using eq by auto
  qed
  have const: "power_system A k = power_system B k" if j: "j \<le> k" "j < 3" "power_system A j = power_system A (Suc j)" for j
  proof -
    have "power_system B j = power_system B (Suc j)" using j(3) le3[of j] le3[of "Suc j"] j(2) by simp
    from power_system_constant[OF this, of "k - j"] power_system_constant[OF j(3), of "k - j"] show ?thesis using le3[of j] j(1,2) by simp
  qed
  have N: "Suc 1 = 2" "Suc 2 = 3" by simp_all
  show ?thesis
  proof (cases "k \<le> 3")
    case True thus ?thesis by (rule le3)
  next
    case False
    hence k: "4 \<le> k" by simp
    show ?thesis
    proof (cases "power_system A 1 = power_system A 2 \<or> power_system A 2 = power_system A 3")
      case True thus ?thesis using const[of 1] const[of 2] k unfolding N by linarith
    next
      case False
      hence n: "power_system A 1 \<noteq> power_system A 2" "power_system A 2 \<noteq> power_system A 3" by blast+
      have "power_system A 4 = UNIV" by (rule three_different_systems[OF A n])
      moreover have "power_system B 4 = UNIV" by (rule three_different_systems[OF B]) (use n eq in simp_all)
      ultimately show ?thesis using power_system_mono[OF A k] power_system_mono[OF B k] by blast
    qed
  qed
qed

subsection \<open>The form of the Kraus space\<close>

lemma parallel_first_system:
  assumes D: "diagonal_system A e f" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
    and i: "\<not> independent_functionals A e f i l" and j: "\<not> independent_functionals A e f j l"
  shows "power_system A 1 = power_system A 0"
proof -
  obtain a where a: "\<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = a * cinner (f l) (M *v e l)" using parallel_functionals[OF i] by blast
  obtain b where b: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)" using parallel_functionals[OF j] by blast
  have "complement A 0 \<subseteq> complement A 1" by (rule parallel_complement[OF D h a b])
  moreover have "complement A 1 \<subseteq> complement A 0" by (rule complement_decreasing[OF diagonal_systemD(1)[OF D]]) simp
  ultimately show ?thesis unfolding complement_eq[symmetric] by blast
qed

lemma dim_insert_functional:
  fixes C :: "complex ^ 'd::finite ^ 'd"
  assumes z: "\<And>X. X \<in> T \<Longrightarrow> hs C X = 0" and a: "hs C X \<noteq> 0"
  shows "mspace.dim (insert X T) = mspace.dim T + 1"
proof -
  have "hs C Y = 0" if "Y \<in> mspace.span T" for Y using that
  proof (induction rule: mspace.span_induct_alt)
    case base show ?case by simp
  next
    case (step c x y) thus ?case using z by (simp add: hs_plus hs_mscale)
  qed
  hence "X \<notin> mspace.span T" using a by blast
  thus ?thesis by (simp add: mspace.dim_insert)
qed

lemma dim_empty: "mspace.dim ({} :: (complex ^ 'd::finite ^ 'd) set) = 0"
  by (simp add: mspace.dim_eq_0)

lemma independent_first_system:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and ind: "\<And>i j. i \<noteq> j \<Longrightarrow> independent_functionals A e f i j"
  shows "3 \<le> mspace.dim (power_system A 1)"
proof -
  note oe = orthonormalD[OF diagonal_systemD(2)[OF D]]
  have in_S: "outer (e i) (e i) \<in> power_system A 1" for i
  proof -
    have "hs W (outer (e i) (e i)) = 0" if W: "W \<in> complement A 1" for W
    proof -
      have "cinner (e i) (W *v e i) = 0" by (rule independent_first[OF D ind W])
      thus ?thesis unfolding hs_outer_general by (rule cinner_zero_flip)
    qed
    hence "outer (e i) (e i) \<in> perp (complement A 1)" unfolding perp_def by blast
    thus ?thesis unfolding perp_perp[OF subspace_power_system] .
  qed
  let ?T = "insert (outer (e 1) (e 1)) (insert (outer (e 2) (e 2)) (insert (outer (e 3) (e 3)) {}))"
  have "mspace.dim ?T = mspace.dim ({} :: (complex ^ 3 ^ 3) set) + 1 + 1 + 1"
    by (subst dim_insert_functional[where C = "outer (e 1) (e 1)"], force simp: hs_outer_left cinner_outer cinner_scale_right oe, force simp: hs_outer_left cinner_outer cinner_scale_right oe,
        subst dim_insert_functional[where C = "outer (e 2) (e 2)"], force simp: hs_outer_left cinner_outer cinner_scale_right oe, force simp: hs_outer_left cinner_outer cinner_scale_right oe,
        subst dim_insert_functional[where C = "outer (e 3) (e 3)"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right oe)
  moreover have "mspace.dim ?T \<le> mspace.dim (power_system A 1)" by (rule mspace.dim_subset) (use in_S in blast)
  ultimately show ?thesis unfolding dim_empty by simp
qed

lemma separated_basis:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and e: "orthonormal e" and s: "\<And>i j. i \<noteq> j \<Longrightarrow> separated A (e i) (e j)"
  shows "\<exists>f. diagonal_system A e f"
proof -
  note oe = orthonormalD[OF e]
  have n: "e i \<noteq> 0" for i using oe[of i i] by auto
  have "\<exists>b. pure_image A (e i) b" for i
  proof -
    obtain j l where h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l" using other_indices[of i] by blast
    show ?thesis by (rule separated_triple_pure[OF ch s[OF h(1)] s[OF h(2)] s[OF h(3)] n n n])
  qed
  then obtain f where f: "\<And>i. pure_image A (e i) (f i)" by metis
  have "orthonormal f" unfolding orthonormal_def
    using both_pure_separated[OF ch f f] s pure_imageD(2)[OF f] by auto
  thus ?thesis unfolding diagonal_system_def using ch e pure_imageD(3)[OF f] by blast
qed

theorem two_dimensional_form:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and d: "mspace.dim (power_system A 1) = 2"
  shows "\<exists>V x. unitary_and_line A V x"
proof -
  have "mspace.dim (mspace.span {mat 1 :: complex ^ 3 ^ 3}) \<le> card {mat 1 :: complex ^ 3 ^ 3}" unfolding mspace.dim_span by (rule mspace.dim_le_card') simp
  hence one: "mspace.dim (mspace.span {mat 1 :: complex ^ 3 ^ 3}) \<le> 1" by simp
  have "\<not> power_system A 1 \<subseteq> mspace.span {mat 1}"
  proof
    assume "power_system A 1 \<subseteq> mspace.span {mat 1}"
    from mspace.dim_subset[OF this] show False using d one by simp
  qed
  from hermitian_element[OF subspace_power_system power_system_adj mspace.subspace_span this]
  obtain H where H: "H \<in> power_system A 1" "adj H = H" "H \<notin> mspace.span {mat 1}" by blast
  have "mspace.dim {H, mat 1} = mspace.dim {mat 1 :: complex ^ 3 ^ 3} + 1" using H(3) by (simp add: mspace.dim_insert)
  moreover have "1 \<le> mspace.dim {mat 1 :: complex ^ 3 ^ 3}"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "{mat 1 :: complex ^ 3 ^ 3} \<subseteq> {0}" using mspace.dim_eq_0[of "{mat 1 :: complex ^ 3 ^ 3}"] by simp
    hence "(mat 1 :: complex ^ 3 ^ 3) $ 1 $ 1 = 0" by simp
    thus False by (simp add: mat_def)
  qed
  ultimately have d2: "2 \<le> mspace.dim (mspace.span {H, mat 1})" unfolding mspace.dim_span by simp
  have "mspace.span {H, mat 1} \<subseteq> power_system A 1" by (rule mspace.span_minimal[OF _ subspace_power_system]) (use H(1) one_in_power_system[OF ch] in blast)
  from mspace.subspace_dim_equal[OF mspace.subspace_span subspace_power_system this] have S: "mspace.span {H, mat 1} = power_system A 1" using d d2 by simp
  obtain U :: "complex ^ 3 ^ 3" and l :: "3 \<Rightarrow> real" where U: "adj U ** U = mat 1" "\<And>i. H *v (U *v axis i 1) = l i *\<^sub>R (U *v axis i 1)"
    using hermitian_eigenbasis[OF H(2)] by blast
  define e where "e i = U *v axis i 1" for i
  have e: "orthonormal e" unfolding orthonormal_def e_def
    using unitary_columns[OF U(1)] by blast
  note oe = orthonormalD[OF e]
  have s: "separated A (e i) (e j)" if ij: "i \<noteq> j" for i j
  proof -
    have "H *v e j = complex_of_real (l j) *s e j" unfolding e_def U(2) by (rule vec_scaleR)
    hence "cinner (H *v e j) (e i) = 0" using oe[of j i] ij by (simp add: cinner_scale_left)
    hence "outer (e i) (e j) \<in> perp {H, mat 1}" using oe[of j i] ij unfolding perp_def by (simp add: hs_outer_general)
    hence "outer (e i) (e j) \<in> complement A 1" unfolding S[symmetric] perp_span .
    thus ?thesis unfolding separated_iff .
  qed
  from separated_basis[OF ch e s] obtain f where D: "diagonal_system A e f" by blast
  have "\<not> (\<forall>i j. i \<noteq> j \<longrightarrow> independent_functionals A e f i j)" using independent_first_system[OF D] d by fastforce
  then obtain j l where jl: "j \<noteq> l" "\<not> independent_functionals A e f j l" by blast
  from parallel_functionals[OF jl(2)] obtain b where b: "\<forall>M\<in>kraus_space A. cinner (f j) (M *v e j) = b * cinner (f l) (M *v e l)" by blast
  obtain i where i: "j \<noteq> i" "l \<noteq> i" using third_index[OF jl(1)] by blast
  have "independent_functionals A e f i l"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    from parallel_first_system[OF D i(1)[symmetric] i(2)[symmetric] jl(1) this jl(2)] have "power_system A 1 = mspace.span {mat 1}" by simp
    thus False using d one by simp
  qed
  from one_independent_diagonal[OF D i(1)[symmetric] i(2)[symmetric] jl(1) b this] show ?thesis by blast
qed

subsection \<open>The dimensions\<close>

lemma orthogonal_unit:
  fixes x :: "complex ^ 3"
  assumes x: "cinner x x = 1"
  shows "\<exists>n. cinner n n = 1 \<and> cinner x n = 0"
proof -
  have x0: "x \<noteq> 0" using x by auto
  have "\<exists>m. \<forall>c. m \<noteq> c *s x"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain c d where c: "axis 1 1 = c *s x" and d: "axis 2 1 = d *s x" by metis
    from arg_cong[OF c, of "\<lambda>v. v $ 1"] arg_cong[OF c, of "\<lambda>v. v $ 2"] arg_cong[OF d, of "\<lambda>v. v $ 2"] show False by (auto simp: axis_def)
  qed
  then obtain m where "\<And>c. m \<noteq> c *s x" by blast
  from common_perp[OF x0 this] show ?thesis by blast
qed

lemma subspace_crossing: "mspace.subspace (crossing x)"
  unfolding mspace.subspace_def
proof (intro conjI ballI allI)
  show "0 \<in> crossing x" using crossingI[of x 0 0] by (simp add: outer_zeros)
next
  fix W Z assume "W \<in> crossing x" "Z \<in> crossing x"
  then obtain r s p q where o: "cinner x r = 0" "cinner x s = 0" "cinner x p = 0" "cinner x q = 0" and WZ: "W = outer x r + outer s x" "Z = outer x p + outer q x"
    unfolding crossing_def by blast
  have "W + Z = outer x (r + p) + outer (s + q) x" unfolding WZ by (simp add: outer_sums)
  thus "W + Z \<in> crossing x" using crossingI[of x "r + p" "s + q"] o by (simp add: cinner_plus)
next
  fix c W assume "W \<in> crossing x"
  then obtain r s where o: "cinner x r = 0" "cinner x s = 0" and W: "W = outer x r + outer s x" unfolding crossing_def by blast
  have "mscale c W = outer x (cnj c *s r) + outer (c *s s) x" unfolding W by (simp add: outer_scales mspace.scale_right_distrib)
  thus "mscale c W \<in> crossing x" using crossingI[of x "cnj c *s r" "c *s s"] o by (simp add: cinner_scale_right)
qed

lemma dim_first:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x"
  shows "mspace.dim (power_system A 1) = 2"
proof -
  note xx = unitary_and_lineD(2)[OF K]
  obtain n where n: "cinner n n = 1" "cinner x n = 0" using orthogonal_unit[OF xx] by blast
  have "complement A 1 = perp {mat 1, outer x x}" unfolding set_eq_iff unitary_and_line_first[OF K] by (simp add: perp_def hs_one hs_outer_left)
  from span_from_complement[OF this] have S: "power_system A 1 = mspace.span {mat 1, outer x x}" .
  have "mspace.dim {mat 1, outer x x} = mspace.dim {outer x x} + 1"
    by (rule dim_insert_functional[where C = "outer n n"]) (simp_all add: hs_outer_left cinner_outer cinner_scale_right n)
  also have "mspace.dim {outer x x} = mspace.dim ({} :: (complex ^ 3 ^ 3) set) + 1"
    by (rule dim_insert_functional[where C = "outer x x"]) (simp_all add: hs_outer_left cinner_outer cinner_scale_right xx)
  finally show ?thesis unfolding S mspace.dim_span dim_empty by simp
qed

lemma second_orthogonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and o: "cinner (adj V *v x) x = 0"
  shows "power_system A 2 = mspace.span {mat 1, outer x x, outer (adj V *v x) (adj V *v x)}"
proof (rule span_from_complement)
  show "complement A 2 = perp {mat 1, outer x x, outer (adj V *v x) (adj V *v x)}"
    unfolding set_eq_iff unitary_and_line_second[OF K refl] using o by (simp add: perp_def hs_one hs_outer_left)
qed

lemma dim_second_orthogonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and o: "cinner (adj V *v x) x = 0"
  shows "mspace.dim (power_system A 2) = 3"
proof -
  let ?y = "adj V *v x"
  note xx = unitary_and_lineD(2)[OF K]
  have yy: "cinner ?y ?y = 1" using unitary_and_line_moves(1)[OF K, of ?y ?y] unfolding unitary_and_line_moves(3)[OF K] xx by simp
  have xy: "cinner x ?y = 0" by (rule cinner_zero_flip[OF o])
  obtain n where n: "cinner n n = 1" "cinner x n = 0" "cinner ?y n = 0" using third_vector[OF xx yy xy] by blast
  have "mspace.dim {mat 1, outer x x, outer ?y ?y} = mspace.dim {outer x x, outer ?y ?y} + 1"
    by (rule dim_insert_functional[where C = "outer n n"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right n)
  also have "mspace.dim {outer x x, outer ?y ?y} = mspace.dim {outer ?y ?y} + 1"
    by (rule dim_insert_functional[where C = "outer x x"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right xx o)
  also have "mspace.dim {outer ?y ?y} = mspace.dim ({} :: (complex ^ 3 ^ 3) set) + 1"
    by (rule dim_insert_functional[where C = "outer ?y ?y"]) (simp_all add: hs_outer_left cinner_outer cinner_scale_right yy)
  finally show ?thesis unfolding second_orthogonal[OF K o] mspace.dim_span dim_empty by simp
qed

lemma dim_crossing:
  fixes x :: "complex ^ 3"
  assumes xx: "cinner x x = 1"
  shows "mspace.dim (crossing x) = 4"
proof -
  obtain u where u: "cinner u u = 1" "cinner x u = 0" using orthogonal_unit[OF xx] by blast
  obtain v where v: "cinner v v = 1" "cinner x v = 0" "cinner u v = 0" and e: "\<And>w. w = cinner x w *s x + cinner u w *s u + cinner v w *s v"
    using third_vector[OF xx u] by blast
  have f: "cinner u x = 0" "cinner v x = 0" "cinner v u = 0" using u v cinner_zero_flip by blast+
  let ?B = "{outer x u, outer x v, outer u x, outer v x}"
  have "crossing x = mspace.span ?B"
  proof
    show "crossing x \<subseteq> mspace.span ?B"
    proof
      fix W assume "W \<in> crossing x"
      then obtain r s where rs: "cinner x r = 0" "cinner x s = 0" "W = outer x r + outer s x" unfolding crossing_def by blast
      have r: "r = cinner u r *s u + cinner v r *s v" "s = cinner u s *s u + cinner v s *s v" using e[of r] e[of s] rs(1,2) by simp_all
      have "W = mscale (cnj (cinner u r)) (outer x u) + mscale (cnj (cinner v r)) (outer x v) + (mscale (cinner u s) (outer u x) + mscale (cinner v s) (outer v x))"
        unfolding rs(3) by (subst r(1), subst r(2)) (simp only: outer_sums outer_scales)
      thus "W \<in> mspace.span ?B" by (simp only:) (intro mspace.span_add mspace.span_scale mspace.span_base; blast)
    qed
    have "?B \<subseteq> crossing x"
      using crossingI[of x u 0] crossingI[of x v 0] crossingI[of x 0 u] crossingI[of x 0 v] u v by (simp add: outer_zeros)
    thus "mspace.span ?B \<subseteq> crossing x" by (rule mspace.span_minimal[OF _ subspace_crossing])
  qed
  moreover have "mspace.dim ?B = mspace.dim {outer x v, outer u x, outer v x} + 1"
    by (rule dim_insert_functional[where C = "outer x u"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right xx u v f)
  moreover have "mspace.dim {outer x v, outer u x, outer v x} = mspace.dim {outer u x, outer v x} + 1"
    by (rule dim_insert_functional[where C = "outer x v"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right xx u v f)
  moreover have "mspace.dim {outer u x, outer v x} = mspace.dim {outer v x} + 1"
    by (rule dim_insert_functional[where C = "outer u x"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right xx u v f)
  moreover have "mspace.dim {outer v x} = mspace.dim ({} :: (complex ^ 3 ^ 3) set) + 1"
    by (rule dim_insert_functional[where C = "outer v x"]) (auto simp: hs_outer_left cinner_outer cinner_scale_right xx u v f)
  ultimately show ?thesis unfolding mspace.dim_span dim_empty by simp
qed

lemma trace_crossing: "W \<in> crossing x \<Longrightarrow> trace W = 0"
proof -
  assume "W \<in> crossing x"
  then obtain r s where "cinner x r = 0" "cinner x s = 0" "W = outer x r + outer s x" unfolding crossing_def by blast
  thus ?thesis using cinner_zero_flip[of x r] by (simp add: trace_add trace_outer)
qed

lemma constant_after: "power_system A j = power_system A (Suc j) \<Longrightarrow> j \<le> k \<Longrightarrow> power_system A k = power_system A j"
  using power_system_constant[of A j "k - j"] by simp

lemma full_after: "channel A \<Longrightarrow> power_system A j = UNIV \<Longrightarrow> j \<le> k \<Longrightarrow> power_system A k = UNIV"
  using power_system_mono[of A j k] by blast

text \<open>The five rows of the table. Here $y=V^*x$ and $z=V^*y$.\<close>

theorem two_dimensional_table:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and y: "y = adj V *v x" and z: "z = adj V *v y"
  shows "\<exists>c. y = c *s x \<Longrightarrow> 1 \<le> k \<Longrightarrow> mspace.dim (power_system A k) = 2"
    "cinner y x = 0 \<Longrightarrow> cinner x z = 0 \<or> (\<exists>c. z = c *s x) \<Longrightarrow> 2 \<le> k \<Longrightarrow> mspace.dim (power_system A k) = 3"
    "cinner y x = 0 \<Longrightarrow> cinner x z \<noteq> 0 \<Longrightarrow> \<not> (\<exists>c. z = c *s x) \<Longrightarrow>
      mspace.dim (power_system A 2) = 3 \<and> mspace.dim (power_system A 3) = 5 \<and> (4 \<le> k \<longrightarrow> power_system A k = UNIV)"
    "cinner y x \<noteq> 0 \<Longrightarrow> \<not> (\<exists>c. y = c *s x) \<Longrightarrow> \<exists>a b. z = a *s x + b *s y \<Longrightarrow> 2 \<le> k \<Longrightarrow> mspace.dim (power_system A k) = 5"
    "cinner y x \<noteq> 0 \<Longrightarrow> \<not> (\<exists>c. y = c *s x) \<Longrightarrow> \<not> (\<exists>a b. z = a *s x + b *s y) \<Longrightarrow>
      mspace.dim (power_system A 2) = 5 \<and> (3 \<le> k \<longrightarrow> power_system A k = UNIV)"
proof -
  note ch = unitary_and_lineD(1)[OF K] and xx = unitary_and_lineD(2)[OF K]
  note iso = unitary_and_line_moves(1)[OF K] and VaV = unitary_and_line_moves(3)[OF K]
  have N: "Suc 1 = 2" "Suc 2 = 3" by simp_all
  have Vy: "V *v y = x" and Vz: "V *v z = y" unfolding y z VaV by (rule refl)+
  have yy: "cinner y y = 1" using iso[of y y] unfolding Vy xx by simp
  have yz: "cinner y z = cinner x y" using iso[of y z] unfolding Vy Vz by simp
  have x0: "x \<noteq> 0" using xx by auto
  have five: "mspace.dim (power_system A k) = 5" if c: "complement A k = crossing u" "cinner u u = 1" for k and u :: "complex ^ 3"
    using dim_perp[OF subspace_power_system, of A k] mspace.dim_subset_UNIV[of "power_system A k"] unfolding c(1) dim_crossing[OF c(2)] dim_matrices by simp
  show "mspace.dim (power_system A k) = 2" if "\<exists>c. y = c *s x" "1 \<le> k"
  proof -
    from that(1) obtain c where "adj V *v x = c *s x" unfolding y by blast
    from unitary_and_line_parallel[OF K this] have "power_system A 1 = power_system A (Suc 1)" unfolding complement_eq N by (rule sym)
    from constant_after[OF this that(2)] show ?thesis unfolding dim_first[OF K, symmetric] by simp
  qed
  show "mspace.dim (power_system A k) = 3" if o: "cinner y x = 0" and h: "cinner x z = 0 \<or> (\<exists>c. z = c *s x)" and k: "2 \<le> k"
  proof -
    have xy: "cinner x y = 0" by (rule cinner_zero_flip[OF o])
    obtain n where n: "cinner n n = 1" "cinner x n = 0" "cinner y n = 0" using third_vector[OF xx yy xy] by blast
    have "cinner x z = 0 \<or> cinner n z = 0" using h cinner_zero_flip[OF n(2)] by (auto simp: cinner_scale_right)
    from unitary_and_line_orthogonal(1)[OF K y z o n this] have "power_system A 2 = power_system A (Suc 2)" unfolding complement_eq N by (rule sym)
    from constant_after[OF this k] show ?thesis using dim_second_orthogonal[OF K o[unfolded y]] by simp
  qed
  show "mspace.dim (power_system A 2) = 3 \<and> mspace.dim (power_system A 3) = 5 \<and> (4 \<le> k \<longrightarrow> power_system A k = UNIV)"
    if o: "cinner y x = 0" and h: "cinner x z \<noteq> 0" "\<not> (\<exists>c. z = c *s x)"
  proof -
    have xy: "cinner x y = 0" by (rule cinner_zero_flip[OF o])
    obtain n where n: "cinner n n = 1" "cinner x n = 0" "cinner y n = 0" and e: "\<And>v. v = cinner x v *s x + cinner y v *s y + cinner n v *s n" using third_vector[OF xx yy xy] by blast
    have yz0: "cinner y z = 0" unfolding yz by (rule xy)
    have nz: "cinner n z \<noteq> 0"
    proof
      assume "cinner n z = 0"
      hence "z = cinner x z *s x" using e[of z] yz0 by simp
      thus False using h(2) by blast
    qed
    note c = unitary_and_line_orthogonal(2,3)[OF K y z o n h(1) nz]
    have "crossing y \<subseteq> complement A 3"
    proof
      fix W assume W: "W \<in> crossing y"
      note en = crossing_entry[OF W]
      show "W \<in> complement A 3" unfolding unitary_and_line_third[OF K y z o] unitary_and_line_second[OF K y]
        using trace_crossing[OF W] crossing_diagonal[OF yy W] en[OF o o] en[OF yz0 yz0] en[OF yz0 o] en[OF o yz0] o by simp
    qed
    hence "complement A 3 = crossing y" using c(1) by blast
    moreover have "power_system A 4 = UNIV" using c(2) unfolding complement_zero .
    ultimately show ?thesis using five[OF _ yy] dim_second_orthogonal[OF K o[unfolded y]] full_after[OF ch] by blast
  qed
  have oblique: "mspace.dim (power_system A 2) = 5 \<and> ((\<exists>a b. z = a *s x + b *s y) \<longrightarrow> power_system A 3 = power_system A 2) \<and> (\<not> (\<exists>a b. z = a *s x + b *s y) \<longrightarrow> power_system A 3 = UNIV)"
    if no: "cinner y x \<noteq> 0" and nyx: "\<not> (\<exists>c. y = c *s x)"
  proof -
    have nyx': "\<And>c. y \<noteq> c *s x" using nyx by blast
    obtain n where n: "cinner n n = 1" "cinner x n = 0" "cinner y n = 0" using common_perp[OF x0 nyx'] by blast
    have n': "cinner n x = 0" "cinner n y = 0" using n cinner_zero_flip by blast+
    have n0: "n \<noteq> 0" using n(1) by auto
    note c = unitary_and_line_oblique[OF K y no nyx' n]
    have "crossing n \<subseteq> complement A 2"
    proof
      fix W assume W: "W \<in> crossing n"
      show "W \<in> complement A 2" unfolding unitary_and_line_second[OF K y]
        using trace_crossing[OF W] crossing_entry[OF W n'(1) n'(1)] crossing_entry[OF W n'(1) n'(2)] crossing_entry[OF W n'(2) n'(1)] crossing_entry[OF W n'(2) n'(2)] by simp
    qed
    hence 1: "mspace.dim (power_system A 2) = 5" using c(1) by (intro five[OF _ n(1)]) blast
    have plane: "(\<exists>a b. z = a *s x + b *s y) \<longleftrightarrow> cinner n z = 0"
    proof
      assume "\<exists>a b. z = a *s x + b *s y"
      thus "cinner n z = 0" using n' by (auto simp: cinner_plus cinner_scale_right)
    next
      assume "cinner n z = 0"
      from spanned_by_two[OF n0 n' this x0 nyx'] show "\<exists>a b. z = a *s x + b *s y" .
    qed
    have inv: "(\<exists>c. V *v n = c *s n) \<longleftrightarrow> cinner n z = 0"
    proof
      assume "\<exists>c. V *v n = c *s n"
      then obtain c where "V *v n = c *s n" by blast
      hence "cinner n z = cnj c * cinner n y" using iso[of n z] unfolding Vz by (simp add: cinner_scale_left)
      thus "cinner n z = 0" using n'(2) by simp
    next
      assume h: "cinner n z = 0"
      have a: "cinner (V *v n) x = 0" "cinner (V *v n) y = 0" using iso[of n y] iso[of n z] h n'(2) unfolding Vy Vz by simp_all
      let ?w = "V *v n - cinner n (V *v n) *s n"
      have w: "cinner n ?w = 0" by (rule unit_part[OF n(1)])
      obtain a' b' where ab: "?w = a' *s x + b' *s y" using spanned_by_two[OF n0 n' w x0 nyx'] by blast
      have "cinner ?w x = 0" "cinner ?w y = 0" using a n' by (simp_all add: cinner_diff cinner_scale_left)
      hence "cinner ?w (a' *s x + b' *s y) = 0" by (simp only: cinner_plus cinner_scale_right mult_zero_right add_0_left)
      hence "cinner ?w ?w = 0" using ab by simp
      hence "V *v n = cinner n (V *v n) *s n" by (simp add: cinner_self_zero)
      thus "\<exists>c. V *v n = c *s n" by blast
    qed
    show ?thesis using 1 c(2,3) unfolding plane inv complement_eq complement_zero by blast
  qed
  show "mspace.dim (power_system A k) = 5" if h: "cinner y x \<noteq> 0" "\<not> (\<exists>c. y = c *s x)" "\<exists>a b. z = a *s x + b *s y" "2 \<le> k"
  proof -
    have "power_system A 2 = power_system A (Suc 2)" using oblique[OF h(1,2)] h(3) unfolding N by simp
    from constant_after[OF this h(4)] show ?thesis using oblique[OF h(1,2)] by simp
  qed
  show "mspace.dim (power_system A 2) = 5 \<and> (3 \<le> k \<longrightarrow> power_system A k = UNIV)" if h: "cinner y x \<noteq> 0" "\<not> (\<exists>c. y = c *s x)" "\<not> (\<exists>a b. z = a *s x + b *s y)"
    using oblique[OF h(1,2)] h(3) full_after[OF ch] by blast
qed

end

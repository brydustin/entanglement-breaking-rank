theory Qubit_Systems
  imports Equal_Gram_Matrices Joint_Eigenbasis
begin

section \<open>The operator system of a qubit channel does not have dimension three\<close>

subsection \<open>Orthonormal bases of $\mathbb C^2$\<close>

definition orthonormal_pair :: "complex ^ 2 \<Rightarrow> complex ^ 2 \<Rightarrow> bool" where
  "orthonormal_pair a b \<longleftrightarrow> cinner a a = 1 \<and> cinner b b = 1 \<and> cinner a b = 0"

lemma orthonormal_pairD:
  assumes "orthonormal_pair a b"
  shows "cinner a a = 1" "cinner b b = 1" "cinner a b = 0" "cinner b a = 0"
  using assms cinner_zero_flip[of a b] by (simp_all add: orthonormal_pair_def)

lemma outer_sum:
  assumes "orthonormal_pair a b"
  shows "outer a a + outer b b = mat 1"
proof -
  define U :: "complex ^ 2 ^ 2" where "U = (\<chi> i j. if j = 1 then a $ i else b $ i)"
  have "adj U ** U = mat 1"
    using orthonormal_pairD[OF assms]
    by (simp add: U_def adj_def matrix_matrix_mult_def vec_eq_iff forall_2 sum_2 mat_def cinner_def)
  hence "U ** adj U = mat 1" by (simp only: matrix_left_right_inverse)
  moreover have "U ** adj U = outer a a + outer b b" by (simp add: U_def adj_def matrix_matrix_mult_def vec_eq_iff sum_2 outer_def)
  ultimately show ?thesis by simp
qed

lemma pair_expansion: "orthonormal_pair a b \<Longrightarrow> v = cinner a v *s a + cinner b v *s b"
  using arg_cong[OF outer_sum, of a b "\<lambda>M. M *v v"] by (simp add: matrix_vector_mult_add_rdistrib cinner_outer)

lemma matrix_outer: "M ** outer u v = outer (M *v u) v" for M :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_matrix_mult_def outer_def matrix_vector_mult_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)

lemma outer_plus: "outer (u + u') v = outer u v + outer u' v" "outer (c *s u) v = mscale c (outer u v)"
  by (simp_all add: outer_def vec_eq_iff algebra_simps)

lemma mscale_vector: "mscale c M *v v = c *s (M *v v)" for M :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)

text \<open>A unit vector is completed to an orthonormal basis.\<close>

lemma complete_pair: "cinner a a = 1 \<Longrightarrow> \<exists>b. orthonormal_pair a b"
  by (rule exI[of _ "\<chi> i. if i = 1 then - cnj (a $ 2) else cnj (a $ 1)"]) (simp add: orthonormal_pair_def cinner_def sum_2 mult.commute add.commute)

lemma unit_multiple: "a \<noteq> 0 \<Longrightarrow> \<exists>r::real. r \<noteq> 0 \<and> cinner (r *\<^sub>R a) (r *\<^sub>R a) = 1" for a :: "complex ^ 'd::finite"
proof -
  assume "a \<noteq> 0"
  hence "norm a \<noteq> 0" by simp
  hence "inverse (norm a) * (inverse (norm a) * (norm a)\<^sup>2) = 1" by (simp add: field_simps power2_eq_square)
  hence "complex_of_real (inverse (norm a) * (inverse (norm a) * (norm a)\<^sup>2)) = 1" by (simp only: of_real_1)
  hence "cinner (inverse (norm a) *\<^sub>R a) (inverse (norm a) *\<^sub>R a) = 1" unfolding cinner_scaled unfolding cinner_self_norm by (simp only: of_real_mult)
  thus ?thesis using \<open>norm a \<noteq> 0\<close> by (intro exI[of _ "inverse (norm a)"]) simp
qed

lemma hermitian_pair:
  fixes H :: "complex ^ 2 ^ 2"
  assumes H: "adj H = H"
  shows "\<exists>a b l m. orthonormal_pair a b \<and> H = mscale l (outer a a) + mscale m (outer b b)"
proof -
  have sym: "cinner v (H *v w) = cinner (H *v v) w" for v w using cinner_adj_left[of H v w] H by simp
  have "\<exists>v\<in>UNIV. \<exists>c. v \<noteq> 0 \<and> H *v v = c *\<^sub>R v"
    by (rule symmetric_eigenvector) (simp_all add: inner_Re_cinner sym exI[of _ "axis 1 1"] axis_eq_0_iff)
  then obtain v c where v: "v \<noteq> 0" "H *v v = c *\<^sub>R v" by blast
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R v) (r *\<^sub>R v) = 1" using unit_multiple[OF v(1)] by blast
  define a where "a = r *\<^sub>R v"
  obtain b where b: "orthonormal_pair a b" using complete_pair r(2) unfolding a_def by blast
  have i: "s *\<^sub>R w = of_real s *s w" for s and w :: "complex ^ 2" by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
  have Ha: "H *v a = of_real c *s a" unfolding a_def i matrix_vector_scale v(2)[unfolded i] by (simp add: vec_eq_iff)
  have "cinner a (H *v b) = 0" unfolding sym Ha cinner_scale_left orthonormal_pairD[OF b] by simp
  hence Hb: "H *v b = cinner b (H *v b) *s b" using pair_expansion[OF b, of "H *v b"] by simp
  have "H = H ** (outer a a + outer b b)" unfolding outer_sum[OF b] by simp
  also have "\<dots> = outer (H *v a) a + outer (H *v b) b" unfolding mult_add matrix_outer ..
  also have "\<dots> = mscale (of_real c) (outer a a) + mscale (cinner b (H *v b)) (outer b b)" by (subst Hb) (simp only: Ha outer_plus)
  finally show ?thesis using b by blast
qed

subsection \<open>Vectors with a unitary relation\<close>

lemma unitary_trace_relation:
  fixes u :: "complex ^ 2 ^ 2"
  assumes u: "adj u ** u = mat 1"
  shows "\<exists>\<delta>. \<delta> \<noteq> 0 \<and> u + mscale \<delta> (adj u) = mscale (trace u) (mat 1)"
proof -
  define \<delta> where "\<delta> = u $ 1 $ 1 * u $ 2 $ 2 - u $ 1 $ 2 * u $ 2 $ 1"
  have u': "u ** adj u = mat 1" using u by (simp only: matrix_left_right_inverse)
  have "(mscale (trace u) (mat 1) - u) ** u = mscale \<delta> (mat 1)"
    by (simp add: vec_eq_iff forall_2 sum_2 matrix_matrix_mult_def mat_def trace_def \<delta>_def algebra_simps)
  hence "(mscale (trace u) (mat 1) - u) ** u ** adj u = mscale \<delta> (adj u)" by (simp add: mult_mscale)
  hence e: "mscale (trace u) (mat 1) - u = mscale \<delta> (adj u)" unfolding matrix_mul_assoc[symmetric] u' by simp
  have "\<delta> \<noteq> 0"
  proof
    assume "\<delta> = 0"
    hence s: "u = mscale (trace u) (mat 1)" using e by (simp add: vec_eq_iff)
    have "mscale (trace u) (mat 1 :: complex ^ 2 ^ 2) $ i $ j = (if i = j then trace u else 0)" for i j by (simp add: mat_def)
    hence "u $ i $ j = (if i = j then trace u else 0)" for i j using s by metis
    hence "u $ 1 $ 2 = 0" "u $ 1 $ 1 = trace u" "u $ 2 $ 2 = trace u" by simp_all
    hence "trace u = 0" using \<open>\<delta> = 0\<close> unfolding \<delta>_def by simp
    hence "u = 0" using s by (simp add: vec_eq_iff)
    hence "(mat 1 :: complex ^ 2 ^ 2) = 0" using u by simp
    hence "(mat 1 :: complex ^ 2 ^ 2) $ 1 $ 1 = 0" by simp
    thus False by (simp add: mat_def)
  qed
  moreover have "u + mscale \<delta> (adj u) = mscale (trace u) (mat 1)" using e by (simp add: algebra_simps)
  ultimately show ?thesis by blast
qed

lemma equal_gram_relation:
  fixes x y :: "'k::finite \<Rightarrow> complex ^ 2"
  assumes G: "\<And>i j. cinner (y i) (y j) = cinner (x i) (x j)" and o: "(\<Sum>i\<in>UNIV. cinner (x i) (y i)) = 0" and one: "(\<Sum>i\<in>UNIV. cinner (x i) (x i)) = 1"
  shows "\<exists>\<kappa>. \<forall>i j. cinner (x i) (y j) = \<kappa> * cinner (y i) (x j)"
proof -
  obtain u :: "complex ^ 2 ^ 2" where u: "\<And>i. u *v x i = y i" and iso: "\<And>v w. v \<in> vec.span (range x) \<Longrightarrow> w \<in> vec.span (range x) \<Longrightarrow> cinner (u *v v) (u *v w) = cinner v w"
    using equal_gram_matrices[of y x] G by blast
  show ?thesis
  proof (cases "vec.span (range x) = UNIV")
    case True
    have "adj u ** u = mat 1"
    proof -
      have "cinner v ((adj u ** u) *v w) = cinner v w" for v w
        using iso[of v w] True cinner_adj_left[of "adj u" v "u *v w"] by (simp add: matrix_vector_mul_assoc[symmetric])
      hence "cinner v ((adj u ** u) *v w - w) = 0" for v w by (simp add: cinner_diff)
      hence "(adj u ** u) *v w = w" for w by (metis cinner_self_zero eq_iff_diff_eq_0)
      thus ?thesis by (simp add: matrix_eq)
    qed
    then obtain \<delta> where d: "\<delta> \<noteq> 0" "u + mscale \<delta> (adj u) = mscale (trace u) (mat 1)" using unitary_trace_relation by blast
    have ap: "y i + \<delta> *s (adj u *v x i) = trace u *s x i" for i
      using arg_cong[OF d(2), of "\<lambda>M. M *v x i"] by (simp add: u matrix_vector_mult_add_rdistrib mscale_vector)
    have "(\<Sum>i\<in>UNIV. cinner (x i) (adj u *v x i)) = (\<Sum>i\<in>UNIV. cnj (cinner (x i) (y i)))"
      using cinner_adj_left[of "adj u" "x i" "x i" for i] by (simp add: u cinner_commute[symmetric])
    hence z: "(\<Sum>i\<in>UNIV. cinner (x i) (adj u *v x i)) = 0" using o by (simp flip: cnj_sum)
    have "trace u = trace u * (\<Sum>i\<in>UNIV. cinner (x i) (x i))" using one by simp
    also have "\<dots> = (\<Sum>i\<in>UNIV. cinner (x i) (y i + \<delta> *s (adj u *v x i)))" unfolding ap cinner_scale_right sum_distrib_left ..
    also have "\<dots> = (\<Sum>i\<in>UNIV. cinner (x i) (y i)) + \<delta> * (\<Sum>i\<in>UNIV. cinner (x i) (adj u *v x i))" unfolding cinner_plus cinner_scale_right sum.distrib sum_distrib_left ..
    finally have "trace u = 0" using o z by simp
    hence y: "y i = (- \<delta>) *s (adj u *v x i)" for i using ap[of i] by (simp add: eq_neg_iff_add_eq_0 vec_eq_iff)
    have "cinner (x i) (y j) = (- \<delta>) * cinner (y i) (x j)" for i j
      unfolding y[of j] cinner_scale_right using cinner_adj_left[of "adj u" "x i" "x j"] by (simp add: u)
    thus ?thesis by blast
  next
    case False
    then obtain a where "a \<notin> vec.span (range x)" by blast
    then obtain q where q: "\<And>i. cinner q (x i) = 0" "cinner q a = 1" using orthogonal_component by (metis rangeI)
    define g :: "complex ^ 2" where "g = (\<chi> i. if i = 1 then - cnj (q $ 2) else cnj (q $ 1))"
    have "q \<noteq> 0" using q(2) by auto
    have "\<exists>c. x i = c *s g" for i
    proof -
      have e: "cnj (q $ 1) * x i $ 1 + cnj (q $ 2) * x i $ 2 = 0" using q(1)[of i] by (simp add: cinner_def sum_2)
      show ?thesis
      proof (cases "q $ 1 = 0")
        case True
        hence "q $ 2 \<noteq> 0" using \<open>q \<noteq> 0\<close> by (simp add: vec_eq_iff forall_2)
        thus ?thesis using e True by (intro exI[of _ "- x i $ 1 / cnj (q $ 2)"]) (simp add: vec_eq_iff forall_2 g_def)
      next
        case F: False
        have "x i $ 1 = x i $ 2 / cnj (q $ 1) * (- cnj (q $ 2))" using e F by (simp add: field_simps eq_neg_iff_add_eq_0)
        thus ?thesis using F by (intro exI[of _ "x i $ 2 / cnj (q $ 1)"]) (simp add: vec_eq_iff forall_2 g_def)
      qed
    qed
    then obtain \<xi> where \<xi>: "\<And>i. x i = \<xi> i *s g" by metis
    have y: "y i = \<xi> i *s (u *v g)" for i unfolding u[symmetric] \<xi> matrix_vector_scale ..
    have e: "cinner (c *s v) (c *s w) = cnj c * c * cinner v w" for c and v w :: "complex ^ 2"
      unfolding cinner_scale_left cinner_scale_right by (simp only: mult_ac)
    have "(\<Sum>i\<in>UNIV. cnj (\<xi> i) * \<xi> i) * cinner g (u *v g) = 0"
      using o unfolding y unfolding \<xi> e sum_distrib_right[symmetric] .
    moreover have "(\<Sum>i\<in>UNIV. cnj (\<xi> i) * \<xi> i) * cinner g g = 1" using one unfolding \<xi> e sum_distrib_right[symmetric] .
    ultimately have "cinner g (u *v g) = 0" by auto
    hence "cinner (x i) (y j) = 0" for i j unfolding \<xi> y cinner_scale_left cinner_scale_right by simp
    thus ?thesis by (intro exI[of _ 0]) simp
  qed
qed


subsection \<open>Systems of codimension one\<close>

lemma perp_power_system_adj:
  assumes Z: "Z \<in> perp (power_system A k)"
  shows "adj Z \<in> perp (power_system A k)"
  unfolding perp_def
proof (intro CollectI ballI)
  fix X assume "X \<in> power_system A k"
  hence "hs (adj X) Z = 0" using Z power_system_adj unfolding perp_def by blast
  hence "hs Z (adj X) = 0" using hs_commute[of Z "adj X"] by simp
  moreover have "hs X (adj Z) = hs Z (adj X)"
    using trace_mult_hs[of "adj X" "adj Z"] trace_mult_hs[of "adj Z" "adj X"] trace_cyclic[of "adj X" "adj Z"] by simp
  ultimately show "hs X (adj Z) = 0" by simp
qed

lemma codimension_one_complement:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and dim: "mspace.dim (power_system A k) + 1 = CARD('d) * CARD('d)"
  shows "\<exists>H. H \<noteq> 0 \<and> adj H = H \<and> trace H = 0 \<and> H \<in> perp (power_system A k) \<and> (\<forall>W\<in>perp (power_system A k). \<exists>c. W = mscale c H)"
proof -
  let ?N = "perp (power_system A k)"
  have "mspace.dim ?N = 1" using dim_perp[OF subspace_power_system[of A k]] dim by linarith
  then obtain B where B: "B \<subseteq> ?N" "?N \<subseteq> mspace.span B" "card B = 1" "mspace.independent B" using mspace.basis_exists[of ?N] by metis
  then obtain Z where Z: "B = {Z}" using card_1_singletonE by metis
  have N: "\<exists>c. W = mscale c Z" if "W \<in> ?N" for W using B(2) that unfolding Z mspace.span_singleton by blast
  have ZN: "Z \<in> ?N" using B(1) Z by simp
  have Z0: "Z \<noteq> 0" using B(4) mspace.dependent_zero[of B] unfolding Z by blast
  define H where "H = (if Z + adj Z = 0 then mscale \<i> Z else Z + adj Z)"
  have H0: "H \<noteq> 0" using Z0 by (auto simp: H_def vec_eq_iff)
  have Hh: "adj H = H"
  proof (cases "Z + adj Z = 0")
    case True
    hence "adj Z = mscale (- 1) Z" by (simp add: vec_eq_iff eq_neg_iff_add_eq_0 add.commute)
    thus ?thesis using True by (simp add: H_def mult_mscale vec_eq_iff)
  next
    case False thus ?thesis by (simp add: H_def adj_add add.commute)
  qed
  have HN: "H \<in> ?N" using mspace.subspace_scale[OF subspace_perp ZN] mspace.subspace_add[OF subspace_perp ZN perp_power_system_adj[OF ZN]] by (simp add: H_def)
  obtain c where c: "H = mscale c Z" using N[OF HN] by blast
  have c0: "c \<noteq> 0" using H0 c by (auto simp: vec_eq_iff)
  have "\<exists>b. W = mscale b H" if W: "W \<in> ?N" for W
  proof -
    obtain b where "W = mscale b Z" using N[OF W] by blast
    hence "W = mscale (b / c) H" using c0 by (simp add: c vec_eq_iff)
    thus ?thesis by blast
  qed
  moreover have "trace H = 0" using HN one_in_power_system[OF ch, of k] unfolding hs_one[symmetric] perp_def by blast
  ultimately show ?thesis using H0 Hh HN by blast
qed

lemma perp_first_system: "W \<in> perp (power_system A 1) \<longleftrightarrow> (\<forall>i j. hs (adj (A i) ** A j) W = 0)"
proof -
  have e: "power_system A 1 = operator_system A" using operator_system_power[where A = A and B = A and k = 1] by simp
  show ?thesis unfolding e operator_system_def perp_span unfolding perp_def products_def by auto
qed

lemma hs_product_outer: "hs (adj M ** N) (outer u v) = cinner (N *v v) (M *v u)" for M N :: "complex ^ 'd::finite ^ 'd"
  unfolding hs_outer_general matrix_vector_mul_assoc[symmetric] by (rule cinner_adj_left)

lemma channel_columns:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and u v :: "complex ^ 'd"
  assumes "channel A"
  shows "(\<Sum>i\<in>UNIV. cinner (A i *v u) (A i *v v)) = cinner u v"
proof -
  have s: "(\<Sum>i\<in>I. F i) *v v = (\<Sum>i\<in>I. F i *v v)" for I and F :: "'k \<Rightarrow> complex ^ 'd ^ 'd"
    by (induction I rule: infinite_finite_induct) (simp_all add: matrix_vector_mult_add_rdistrib)
  have "cinner u v = cinner u ((\<Sum>i\<in>UNIV. adj (A i) ** A i) *v v)" using assms by (simp add: channel_def)
  also have "\<dots> = (\<Sum>i\<in>UNIV. cinner u (adj (A i) *v (A i *v v)))"
    unfolding s by (simp add: cinner_def sum_distrib_left matrix_vector_mul_assoc) (rule sum.swap)
  also have "\<dots> = (\<Sum>i\<in>UNIV. cinner (A i *v u) (A i *v v))" using cinner_adj_left[of "adj (A i)" u "A i *v v" for i] by simp
  finally show ?thesis by simp
qed

theorem qubit_system_not_three:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 2 ^ 2"
  assumes ch: "channel A"
  shows "mspace.dim (power_system A 1) \<noteq> 3"
proof
  assume "mspace.dim (power_system A 1) = 3"
  hence "mspace.dim (power_system A 1) + 1 = CARD(2) * CARD(2)" by simp
  from codimension_one_complement[OF ch this] obtain H where H: "H \<noteq> 0" "adj H = H" "trace H = 0" "H \<in> perp (power_system A 1)"
    and N: "\<And>W. W \<in> perp (power_system A 1) \<Longrightarrow> \<exists>c. W = mscale c H" by blast
  obtain a b l m where ab: "orthonormal_pair a b" and Hab: "H = mscale l (outer a a) + mscale m (outer b b)" using hermitian_pair[OF H(2)] by blast
  note o = orthonormal_pairD[OF ab]
  have "trace H = l + m" using o by (simp add: Hab trace_add) (simp add: trace_def outer_def cinner_def sum_distrib_left[symmetric] mult.commute)
  hence m: "m = - l" using H(3) by (simp add: eq_neg_iff_add_eq_0 add.commute)
  have l0: "l \<noteq> 0" using H(1) unfolding Hab m by (auto simp: vec_eq_iff)
  let ?x = "\<lambda>i. A i *v a" and ?y = "\<lambda>i. A i *v b"
  have G: "cinner (?y i) (?y j) = cinner (?x i) (?x j)" for i j
  proof -
    have "hs (adj (A j) ** A i) H = 0" using H(4) unfolding perp_first_system by blast
    hence "l * (cinner (?x i) (?x j) - cinner (?y i) (?y j)) = 0" unfolding Hab m hs_plus hs_mscale hs_product_outer by (simp add: algebra_simps)
    thus ?thesis using l0 by simp
  qed
  obtain \<kappa> where k: "\<And>i j. cinner (?x i) (?y j) = \<kappa> * cinner (?y i) (?x j)"
    using equal_gram_relation[of ?y ?x, OF G] channel_columns[OF ch, of a b] channel_columns[OF ch, of a a] o by auto
  let ?W = "outer b a + mscale (- \<kappa>) (outer a b)"
  have "hs (adj (A j) ** A i) ?W = 0" for i j unfolding hs_plus hs_mscale hs_product_outer using k[of i j] by simp
  hence "?W \<in> perp (power_system A 1)" unfolding perp_first_system by blast
  then obtain c where c: "?W = mscale c H" using N by blast
  have "cinner b (?W *v a) = 1" unfolding matrix_vector_mult_add_rdistrib mscale_vector cinner_outer cinner_plus cinner_scale_right using o by simp
  moreover have "cinner b (mscale c H *v a) = 0" unfolding Hab mscale_vector matrix_vector_mult_add_rdistrib cinner_outer cinner_plus cinner_scale_right using o by simp
  ultimately show False unfolding c by simp
qed


subsection \<open>The classification\<close>

lemma channel_product:
  assumes "channel A"
  shows "channel (\<lambda>p. A (fst p) ** A (snd p))" "kraus_map (\<lambda>p. A (fst p) ** A (snd p)) = kraus_map A ^^ 2"
proof -
  have "(\<Sum>p\<in>UNIV. adj (A (fst p) ** A (snd p)) ** (A (fst p) ** A (snd p))) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. adj (A j) ** (adj (A i) ** A i) ** A j)"
    by (simp add: sum.cartesian_product case_prod_unfold adj_mult matrix_mul_assoc flip: UNIV_Times_UNIV)
  also have "\<dots> = (\<Sum>j\<in>UNIV. adj (A j) ** (\<Sum>i\<in>UNIV. adj (A i) ** A i) ** A j)" unfolding matrix_sum_mult by (rule sum.swap)
  also have "\<dots> = mat 1" using assms by (simp add: channel_def)
  finally show "channel (\<lambda>p. A (fst p) ** A (snd p))" unfolding channel_def .
  have "kraus_map (\<lambda>p. A (fst p) ** A (snd p)) X = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. A i ** (A j ** X ** adj (A j)) ** adj (A i))" for X
    by (simp add: kraus_map_def sum.cartesian_product case_prod_unfold adj_mult matrix_mul_assoc flip: UNIV_Times_UNIV)
  thus "kraus_map (\<lambda>p. A (fst p) ** A (snd p)) = kraus_map A ^^ 2"
    by (simp add: fun_eq_iff numeral_2_eq_2 kraus_map_def matrix_sum_mult)
qed

theorem qubit_system_dimension:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 2 ^ 2"
  assumes ch: "channel A"
  shows "mspace.dim (power_system A 1) \<in> {1, 2, 4}" "mspace.dim (power_system A 2) \<in> {1, 2, 4}"
proof -
  have D: "mspace.dim (power_system B 1) \<in> {1, 2, 4}" if B: "channel B" for B :: "'j::finite \<Rightarrow> complex ^ 2 ^ 2"
  proof -
    let ?S = "power_system B 1"
    have "mspace.dim ?S \<noteq> 0"
    proof
      assume "mspace.dim ?S = 0"
      hence "mat 1 \<in> {0 :: complex ^ 2 ^ 2}" using one_in_power_system[OF B, of 1] unfolding mspace.dim_eq_0 by blast
      hence "(mat 1 :: complex ^ 2 ^ 2) $ 1 $ 1 = 0" by simp
      thus False by (simp add: mat_def)
    qed
    moreover have "mspace.dim ?S \<le> 4" using dim_perp[OF subspace_power_system[of B 1]] by simp
    moreover have "mspace.dim ?S \<noteq> 3" by (rule qubit_system_not_three[OF B])
    ultimately have "mspace.dim ?S = 1 \<or> mspace.dim ?S = 2 \<or> mspace.dim ?S = 4" by linarith
    thus ?thesis by blast
  qed
  show "mspace.dim (power_system A 1) \<in> {1, 2, 4}" by (rule D[OF ch])
  let ?B = "\<lambda>p. A (fst p) ** A (snd p)"
  have "power_system ?B 1 = operator_system ?B" using operator_system_power[where A = ?B and B = ?B and k = 1] by simp
  also have "\<dots> = power_system A 2" by (rule operator_system_power[OF channel_product(2)[OF ch]])
  finally show "mspace.dim (power_system A 2) \<in> {1, 2, 4}" using D[OF channel_product(1)[OF ch]] by simp
qed

end

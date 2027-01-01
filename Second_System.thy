theory Second_System
  imports Scalar_Operator_Systems
begin

section \<open>The first operator system does not determine the second\<close>

subsection \<open>Orthonormal families extend to unitary matrices\<close>

lemma mult_diff: "(A - B) ** C = A ** C - B ** C" "C ** (A - B) = C ** A - C ** B" for A B C :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_matrix_mult_def vec_eq_iff sum_subtractf algebra_simps)

lemma adj_minus: "adj (A - B) = adj A - adj B" "adj (- A) = - adj A" for A B :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: adj_def vec_eq_iff)

lemma unitary_completion:
  fixes v :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes v: "\<And>i j. i \<in> J \<Longrightarrow> j \<in> J \<Longrightarrow> cinner (v i) (v j) = (if i = j then 1 else 0)"
  shows "\<exists>U :: complex ^ 'd ^ 'd. adj U ** U = mat 1 \<and> (\<forall>i\<in>J. U *v axis i 1 = v i)"
proof -
  have "finite F \<Longrightarrow> \<exists>w. (\<forall>i\<in>J. w i = v i) \<and> (\<forall>i\<in>J \<union> F. \<forall>j\<in>J \<union> F. cinner (w i) (w j) = (if i = j then 1 else 0))" for F :: "'d set"
  proof (induction F rule: finite_induct)
    case empty thus ?case using v by (intro exI[of _ v]) simp
  next
    case (insert k F)
    then obtain w where w: "\<forall>i\<in>J. w i = v i" "\<forall>i\<in>J \<union> F. \<forall>j\<in>J \<union> F. cinner (w i) (w j) = (if i = j then 1 else 0)" by blast
    show ?case
    proof (cases "k \<in> J \<union> F")
      case True
      hence "J \<union> insert k F = J \<union> F" by blast
      thus ?thesis using w by (intro exI[of _ w]) simp
    next
      case False
      have "vec.span (w ` (J \<union> F)) \<noteq> UNIV"
      proof
        assume u: "vec.span (w ` (J \<union> F)) = UNIV"
        have "CARD('d) = vec.dim (w ` (J \<union> F))" using vec.dim_span[of "w ` (J \<union> F)"] unfolding u vec_dim_card .
        also have "\<dots> \<le> card (w ` (J \<union> F))" by (rule vec.dim_le_card') simp
        also have "\<dots> \<le> card (J \<union> F)" by (rule card_image_le) simp
        also have "\<dots> < CARD('d)" using False by (intro psubset_card_mono) auto
        finally show False by simp
      qed
      then obtain a where "a \<notin> vec.span (w ` (J \<union> F))" by blast
      from orthogonal_component[OF this] obtain q where q: "\<And>i. i \<in> J \<union> F \<Longrightarrow> cinner q (w i) = 0" "cinner q a = 1" by blast
      hence "q \<noteq> 0" by auto
      then obtain r :: real where r: "cinner (r *\<^sub>R q) (r *\<^sub>R q) = 1" using unit_multiple by blast
      have o: "cinner (r *\<^sub>R q) (w i) = 0" "cinner (w i) (r *\<^sub>R q) = 0" if "i \<in> J \<union> F" for i
        using q(1)[OF that] cinner_zero_flip[OF q(1)[OF that]] by (simp_all add: cinner_scaled)
      define w' where "w' = w(k := r *\<^sub>R q)"
      have w': "w' k = r *\<^sub>R q" "\<And>i. i \<in> J \<union> F \<Longrightarrow> w' i = w i" using False by (auto simp: w'_def)
      have "\<forall>i\<in>J. w' i = v i" using w(1) w'(2) by simp
      moreover have "cinner (w' i) (w' j) = (if i = j then 1 else 0)" if "i \<in> J \<union> insert k F" "j \<in> J \<union> insert k F" for i j
      proof -
        have "i = k \<or> i \<in> J \<union> F" "j = k \<or> j \<in> J \<union> F" using that by auto
        thus ?thesis using False r o w(2) w' by (elim disjE) auto
      qed
      ultimately show ?thesis by blast
    qed
  qed
  from this[OF finite_class.finite_UNIV] obtain w :: "'d \<Rightarrow> complex ^ 'd" where w: "\<forall>i\<in>J. w i = v i" "\<And>i j. cinner (w i) (w j) = (if i = j then 1 else 0)" by auto
  define U :: "complex ^ 'd ^ 'd" where "U = (\<chi> r i. w i $ r)"
  have "(adj U ** U) $ i $ j = cinner (w i) (w j)" for i j by (simp add: U_def adj_def matrix_matrix_mult_def cinner_def)
  hence "adj U ** U = mat 1" by (simp add: w(2) vec_eq_iff mat_def)
  moreover have "U *v axis i 1 = w i" for i unfolding axis_entry(2) by (simp add: U_def vec_eq_iff)
  ultimately show ?thesis using w(1) by auto
qed

lemma unitary_with_pair:
  fixes x y :: "complex ^ 'd::finite"
  assumes ab: "a \<noteq> b" and xy: "cinner x x = 1" "cinner y y = 1" "cinner x y = 0"
  shows "\<exists>U :: complex ^ 'd ^ 'd. adj U ** U = mat 1 \<and> U *v axis a 1 = x \<and> U *v axis b 1 = y"
proof -
  have "cinner (if i = a then x else y) (if j = a then x else y) = (if i = j then 1 else 0)" if "i \<in> {a, b}" "j \<in> {a, b}" for i j
    using that ab xy cinner_zero_flip[OF xy(3)] by auto
  from unitary_completion[of "{a, b}" "\<lambda>i. if i = a then x else y", OF this] show ?thesis using ab by auto
qed

subsection \<open>Unitarily invariant spaces of matrices\<close>

lemma diagonal_conjugation:
  fixes Y :: "complex ^ 'd::finite ^ 'd" and s :: "'d \<Rightarrow> complex"
  defines "D \<equiv> (\<chi> i j. if i = j then s i else 0) :: complex ^ 'd ^ 'd"
  shows "(adj D ** Y ** D) $ i $ j = cnj (s i) * Y $ i $ j * s j"
    and "(\<And>i. cnj (s i) * s i = 1) \<Longrightarrow> adj D ** D = mat 1"
proof -
  have 1: "(adj D ** M) $ i $ j = cnj (s i) * M $ i $ j" for M i j
  proof -
    have "(adj D ** M) $ i $ j = (\<Sum>k\<in>UNIV. if k = i then cnj (s i) * M $ i $ j else 0)"
      unfolding matrix_matrix_mult_def adj_def D_def vec_lambda_beta by (rule sum.cong) auto
    thus ?thesis by simp
  qed
  have "(adj D ** Y ** D) $ i $ j = (\<Sum>k\<in>UNIV. if k = j then cnj (s i) * Y $ i $ j * s j else 0)"
    unfolding matrix_matrix_mult_def[of "adj D ** Y"] vec_lambda_beta 1 by (rule sum.cong) (auto simp: D_def)
  thus "(adj D ** Y ** D) $ i $ j = cnj (s i) * Y $ i $ j * s j" by simp
  assume "\<And>i. cnj (s i) * s i = 1"
  thus "adj D ** D = mat 1" unfolding vec_eq_iff 1 by (simp add: D_def mat_def)
qed

lemma hs_rank_one: "hs (outer x y) Z = cinner x (Z *v y)" for Z :: "complex ^ 'd::finite ^ 'd"
  by (simp add: hs_def outer_def cinner_def matrix_vector_mult_def sum_distrib_left mult_ac)

theorem unitarily_invariant_space:
  fixes V :: "(complex ^ 'd::finite ^ 'd) set"
  assumes V: "mspace.subspace V" and inv: "\<And>U X. adj U ** U = mat 1 \<Longrightarrow> X \<in> V \<Longrightarrow> adj U ** X ** U \<in> V"
    and one: "mat 1 \<in> V" and X: "X \<in> V" "\<And>c. X \<noteq> mscale c (mat 1)"
  shows "V = UNIV"
proof -
  note add = mspace.subspace_add[OF V] and sc = mspace.subspace_scale[OF V] and diff = mspace.subspace_diff[OF V]
  obtain x y where xy: "cinner x y = 0" "cinner x (X *v y) \<noteq> 0" using scalar_from_orthogonal_pairs[of X] X(2) by blast
  have "x \<noteq> 0" "y \<noteq> 0" using xy(2) by auto
  then obtain r s :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R x) (r *\<^sub>R x) = 1" and s: "s \<noteq> 0" "cinner (s *\<^sub>R y) (s *\<^sub>R y) = 1" using unit_multiple by meson
  have "\<exists>a b :: 'd. a \<noteq> b"
  proof (rule ccontr)
    assume h: "\<not> ?thesis"
    obtain z :: 'd where True by blast
    have "X = mscale (X $ z $ z) (mat 1)" unfolding vec_eq_iff using h by (simp add: mat_def) metis
    thus False using X(2) by blast
  qed
  then obtain a b :: 'd where ab: "a \<noteq> b" by blast
  have "cinner (r *\<^sub>R x) (s *\<^sub>R y) = 0" using xy(1) by (simp add: cinner_scaled)
  from unitary_with_pair[OF ab r(2) s(2) this] obtain U :: "complex ^ 'd ^ 'd" where U: "adj U ** U = mat 1" "U *v axis a 1 = r *\<^sub>R x" "U *v axis b 1 = s *\<^sub>R y" by blast
  define Y where "Y = adj U ** X ** U"
  have YV: "Y \<in> V" unfolding Y_def by (rule inv[OF U(1) X(1)])
  have sR: "s *\<^sub>R y = of_real s *s y" by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
  have "Y $ a $ b = cinner (axis a 1) (Y *v axis b 1)" unfolding axis_entry by simp
  also have "\<dots> = cinner (r *\<^sub>R x) (X *v (s *\<^sub>R y))" unfolding Y_def matrix_vector_mul_assoc[symmetric] U(3)
    using cinner_adj_left[of "adj U" "axis a 1" "X *v (s *\<^sub>R y)"] by (simp add: U(2))
  also have "\<dots> = of_real (r * s) * cinner x (X *v y)" unfolding sR matrix_vector_scale by (simp add: cinner_scaled cinner_scale_right)
  finally have Yab: "Y $ a $ b \<noteq> 0" using r(1) s(1) xy(2) by simp
  define d where "d c t = ((\<chi> i j. if i = j then (if i = c then t else 1) else 0) :: complex ^ 'd ^ 'd)" for c t
  have dV: "adj (d c t) ** M ** d c t \<in> V" if "cnj t * t = 1" "M \<in> V" for c t M
    using diagonal_conjugation(2)[of "\<lambda>i. if i = c then t else 1"] that unfolding d_def by (intro inv) simp_all
  have de: "(adj (d c t) ** M ** d c t) $ i $ j = cnj (if i = c then t else 1) * M $ i $ j * (if j = c then t else 1)" for c t M i j
    unfolding d_def by (rule diagonal_conjugation(1))
  define Y1 where "Y1 = Y - adj (d a (- 1)) ** Y ** d a (- 1)"
  define Y2 where "Y2 = Y1 - adj (d b (- 1)) ** Y1 ** d b (- 1)"
  define Y3 where "Y3 = Y2 + mscale \<i> (adj (d a \<i>) ** Y2 ** d a \<i>)"
  have "Y1 \<in> V" unfolding Y1_def using YV by (intro diff dV) simp_all
  hence "Y2 \<in> V" unfolding Y2_def by (intro diff dV) simp_all
  hence "Y3 \<in> V" unfolding Y3_def by (intro add sc dV) simp_all
  moreover have "Y3 $ i $ j = (if i = a \<and> j = b then 8 * Y $ a $ b else 0)" for i j
  proof -
    have 1: "Y1 $ i $ j = (if (i = a) = (j = a) then 0 else 2 * Y $ i $ j)" unfolding Y1_def vector_minus_component de by simp
    have 2: "Y2 $ i $ j = (if (i = b) = (j = b) then 0 else 2 * Y1 $ i $ j)" unfolding Y2_def vector_minus_component de by simp
    show ?thesis unfolding Y3_def vector_add_component mscale_entry de 2 1 using ab by (simp, simp add: complex_eq_iff)
  qed
  hence "outer (axis a 1) (axis b 1) = mscale (1 / (8 * Y $ a $ b)) Y3" using Yab by (simp add: vec_eq_iff outer_def axis_def)
  ultimately have E: "outer (axis a 1) (axis b 1) \<in> V" by (simp only: sc)
  have "Z = 0" if Z: "Z \<in> perp V" for Z
  proof -
    have "cinner x (Z *v y) = 0" if o: "cinner x y = 0" for x y
    proof (cases "x = 0 \<or> y = 0")
      case True thus ?thesis by (elim disjE) simp_all
    next
      case False
      then obtain r s :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R x) (r *\<^sub>R x) = 1" and s: "s \<noteq> 0" "cinner (s *\<^sub>R y) (s *\<^sub>R y) = 1" using unit_multiple by meson
      have "cinner (r *\<^sub>R x) (s *\<^sub>R y) = 0" using o by (simp add: cinner_scaled)
      from unitary_with_pair[OF ab r(2) s(2) this] obtain W :: "complex ^ 'd ^ 'd" where W: "adj W ** W = mat 1" "W *v axis a 1 = r *\<^sub>R x" "W *v axis b 1 = s *\<^sub>R y" by blast
      have "adj (adj W) ** adj W = mat 1" using W(1) by (simp only: adj_adj matrix_left_right_inverse)
      from inv[OF this E] have "outer (r *\<^sub>R x) (s *\<^sub>R y) \<in> V"
        unfolding adj_adj matrix_outer W(2) using arg_cong[OF matrix_outer[of W "axis b 1" "r *\<^sub>R x"], of adj] by (simp add: adj_mult adj_outer W(3))
      hence "hs (outer (r *\<^sub>R x) (s *\<^sub>R y)) Z = 0" using Z by (simp add: perp_def)
      hence "cinner (r *\<^sub>R x) (Z *v (s *\<^sub>R y)) = 0" by (simp only: hs_rank_one)
      moreover have "s *\<^sub>R y = of_real s *s y" by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
      ultimately show ?thesis using r(1) s(1) by (simp add: cinner_scaled matrix_vector_scale cinner_scale_right)
    qed
    then obtain c where c: "Z = mscale c (mat 1)" using scalar_from_orthogonal_pairs by blast
    have "hs (mat 1) Z = 0" using Z one by (simp add: perp_def)
    hence "c * (\<Sum>i\<in>(UNIV :: 'd set). 1) = 0" unfolding c by (simp add: hs_def mat_def if_distrib cong: if_cong)
    thus ?thesis using c by (simp add: vec_eq_iff)
  qed
  hence "perp V = {0}" using mspace.subspace_0[OF subspace_perp] by auto
  hence "V = perp {0}" using perp_perp[OF V] by simp
  thus ?thesis by (simp add: perp_def)
qed

subsection \<open>A unitary after the channel\<close>

lemma operator_system_after_unitary:
  assumes U: "adj U ** U = mat 1"
  shows "power_system (\<lambda>i. U ** A i) 1 = power_system A 1"
proof -
  have "adj (U ** A i) ** mat 1 ** (U ** A j) = adj (A i) ** mat 1 ** A j" for i j
  proof -
    have "adj (U ** A i) ** mat 1 ** (U ** A j) = adj (A i) ** (adj U ** U) ** A j" by (simp add: adj_mult matrix_mul_assoc)
    thus ?thesis unfolding U .
  qed
  thus ?thesis unfolding One_nat_def power_system_Suc_generated_one by simp
qed

lemma channel_after_unitary: "adj U ** U = mat 1 \<Longrightarrow> channel A \<Longrightarrow> channel (\<lambda>i. U ** A i)" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  assume U: "adj U ** U = mat 1" and A: "channel A"
  have "adj (U ** A i) ** (U ** A i) = adj (A i) ** (adj U ** U) ** A i" for i by (simp add: adj_mult matrix_mul_assoc)
  thus ?thesis using A unfolding U by (simp add: channel_def)
qed

theorem second_system_changes:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and ne: "power_system A 1 \<noteq> mspace.span {mat 1}" and two: "power_system A 2 \<noteq> UNIV"
  shows "\<exists>U. adj U ** U = mat 1 \<and> \<not> power_system (\<lambda>i. U ** A i) 2 \<subseteq> power_system A 2"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence h: "power_system (\<lambda>i. U ** A i) 2 \<subseteq> power_system A 2" if "adj U ** U = mat 1" for U using that by blast
  let ?T = "power_system A 2"
  define V where "V = {Y. \<forall>U :: complex ^ 'd ^ 'd. adj U ** U = mat 1 \<longrightarrow> (\<forall>i j. adj (A i) ** (adj U ** Y ** U) ** A j \<in> ?T)}"
  have T: "mspace.subspace ?T" by (rule subspace_power_system)
  have SV: "X \<in> V" if X: "X \<in> power_system A 1" for X
    unfolding V_def
  proof (intro CollectI allI impI)
    fix U :: "complex ^ 'd ^ 'd" and i j assume U: "adj U ** U = mat 1"
    have "X \<in> power_system (\<lambda>i. U ** A i) 1" using X unfolding operator_system_after_unitary[OF U] .
    from power_system_sandwich[OF this, of i j] have "adj (U ** A i) ** X ** (U ** A j) \<in> power_system (\<lambda>i. U ** A i) 2" by (simp only: numeral_2_eq_2 One_nat_def)
    hence "adj (U ** A i) ** X ** (U ** A j) \<in> ?T" using h[OF U] by blast
    thus "adj (A i) ** (adj U ** X ** U) ** A j \<in> ?T" by (simp only: adj_mult matrix_mul_assoc)
  qed
  obtain X where X: "X \<in> power_system A 1" "\<And>c. X \<noteq> mscale c (mat 1)"
  proof (rule ccontr)
    assume "\<not> thesis"
    hence "\<forall>X\<in>power_system A 1. \<exists>c. X = mscale c (mat 1)" using that by blast
    hence "power_system A 1 \<subseteq> mspace.span {mat 1}" unfolding mspace.span_singleton by blast
    moreover have "mspace.span {mat 1} \<subseteq> power_system A 1" using one_in_power_system[OF ch] subspace_power_system by (intro mspace.span_minimal) auto
    ultimately show False using ne by blast
  qed
  have "V = UNIV"
  proof (rule unitarily_invariant_space[OF _ _ SV[OF one_in_power_system[OF ch]] SV[OF X(1)] X(2)])
    have D: "adj (A i) ** (adj U ** Y ** U) ** A j \<in> ?T" if "Y \<in> V" "adj U ** U = mat 1" for Y U :: "complex ^ 'd ^ 'd" and i j
      using that unfolding V_def by blast
    show "mspace.subspace V"
    proof (rule mspace.subspaceI)
      show "0 \<in> V" unfolding V_def using mspace.subspace_0[OF T] by simp
      show "x + y \<in> V" if h: "x \<in> V" "y \<in> V" for x y
        unfolding V_def
      proof (intro CollectI allI impI)
        fix U :: "complex ^ 'd ^ 'd" and i j assume "adj U ** U = mat 1"
        from mspace.subspace_add[OF T D[OF h(1) this, of i j] D[OF h(2) this, of i j]]
        show "adj (A i) ** (adj U ** (x + y) ** U) ** A j \<in> ?T" by (simp only: mult_add)
      qed
      show "mscale c x \<in> V" if h: "x \<in> V" for c x
        unfolding V_def
      proof (intro CollectI allI impI)
        fix U :: "complex ^ 'd ^ 'd" and i j assume "adj U ** U = mat 1"
        from mspace.subspace_scale[OF T D[OF h this, of i j]]
        show "adj (A i) ** (adj U ** mscale c x ** U) ** A j \<in> ?T" by (simp only: mult_mscale)
      qed
    qed
    fix U Y :: "complex ^ 'd ^ 'd" assume U: "adj U ** U = mat 1" and Y: "Y \<in> V"
    show "adj U ** Y ** U \<in> V"
      unfolding V_def
    proof (intro CollectI allI impI)
      fix W :: "complex ^ 'd ^ 'd" and i j assume W: "adj W ** W = mat 1"
      have "adj (U ** W) ** (U ** W) = adj W ** (adj U ** U) ** W" by (simp only: adj_mult matrix_mul_assoc)
      hence "adj (U ** W) ** (U ** W) = mat 1" using W U by simp
      hence "adj (A i) ** (adj (U ** W) ** Y ** (U ** W)) ** A j \<in> ?T" using Y unfolding V_def by blast
      thus "adj (A i) ** (adj W ** (adj U ** Y ** U) ** W) ** A j \<in> ?T" by (simp only: adj_mult matrix_mul_assoc)
    qed
  qed
  hence all: "adj (A i) ** Y ** A j \<in> ?T" for i j Y
  proof -
    have "Y \<in> V" using \<open>V = UNIV\<close> by simp
    hence "\<forall>U :: complex ^ 'd ^ 'd. adj U ** U = mat 1 \<longrightarrow> (\<forall>i j. adj (A i) ** (adj U ** Y ** U) ** A j \<in> ?T)" unfolding V_def by simp
    from spec[OF this, of "mat 1"] show ?thesis by simp
  qed
  have "Z = 0" if Z: "Z \<in> perp ?T" for Z
  proof -
    have "A i ** Z ** adj (A j) = 0" for i j
    proof -
      have "cinner x ((A i ** Z ** adj (A j)) *v y) = 0" for x y
      proof -
        have "adj (A i) ** outer x y ** A j = outer (adj (A i) *v x) (adj (A j) *v y)"
          unfolding matrix_outer using arg_cong[OF matrix_outer[of "adj (A j)" y "adj (A i) *v x"], of adj] by (simp add: adj_mult adj_outer)
        hence "hs (outer (adj (A i) *v x) (adj (A j) *v y)) Z = 0" using Z all[of i "outer x y" j] by (simp add: perp_def)
        thus ?thesis unfolding hs_rank_one cinner_adj_left by (simp only: matrix_vector_mul_assoc matrix_mul_assoc)
      qed
      hence "(A i ** Z ** adj (A j)) *v y = 0" for y by (metis cinner_self_zero)
      thus ?thesis by (simp add: matrix_eq)
    qed
    hence "adj (A i) ** (A i ** Z ** adj (A j)) ** A j = 0" for i j by simp
    hence "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (adj (A i) ** A i) ** Z ** (adj (A j) ** A j)) = 0" by (simp only: matrix_mul_assoc sum.neutral_const)
    hence "(\<Sum>i\<in>UNIV. adj (A i) ** A i) ** Z ** (\<Sum>j\<in>UNIV. adj (A j) ** A j) = 0"
      unfolding matrix_sum_mult by (subst sum.swap)
    thus ?thesis using ch by (simp add: channel_def)
  qed
  hence "perp ?T = {0}" using mspace.subspace_0[OF subspace_perp] by auto
  hence "?T = perp {0}" using perp_perp[OF T] by simp
  thus False using two by (simp add: perp_def)
qed

end

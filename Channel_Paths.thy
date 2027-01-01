theory Channel_Paths
  imports Limit_At_One Dimension_Four_Powers Rank_Bounds
begin

section \<open>A path of unital channels from $\Phi_0/d$ to $\Phi_1/(d+1)$\<close>

text \<open>For a SIC, $(d+1)\sum_ks_ks_k^*\otimes s_ks_k^*=d(I+F)$, where $F$ is the flip.  The proof computes the norm of the
difference.\<close>

theorem sic_identity:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s"
  shows "(real CARD('d) + 1) *\<^sub>R (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ l)))
    = of_nat CARD('d) * ((if i = k \<and> j = l then 1 else 0) + (if i = l \<and> j = k then 1 else 0))"
proof -
  let ?d = "real CARD('d)"
  define c where "c = ?d / (?d + 1)"
  define T where "T p = (case p of ((i, j), (k, l)) \<Rightarrow> \<Sum>m\<in>UNIV. s m $ i * s m $ j * cnj (s m $ k * s m $ l))" for p
  define E where "E p = (case p of ((i, j), (k, l)) \<Rightarrow> (if i = k \<and> j = l then 1 else 0) + (if i = l \<and> j = k then 1 else 0 :: complex))" for p :: "('d \<times> 'd) \<times> ('d \<times> 'd)"
  have n: "cinner (s m) (s m) = 1" and o: "m \<noteq> m' \<Longrightarrow> (cmod (cinner (s m) (s m')))\<^sup>2 = 1 / (?d + 1)" for m m' using S unfolding sic_def by blast+
  have d0: "0 < ?d" by simp
  have TT: "(\<Sum>p\<in>UNIV. T p * cnj (T p)) = (\<Sum>m\<in>UNIV. \<Sum>m'\<in>UNIV. of_real ((cmod (cinner (s m) (s m')))\<^sup>2 * (cmod (cinner (s m) (s m')))\<^sup>2))"
  proof -
    have sq: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. s m $ i * s m $ j * cnj (s m' $ i * s m' $ j)) = cinner (s m') (s m) * cinner (s m') (s m)" for m m'
      unfolding cinner_def sum_product by (intro sum.cong refl) (simp add: mult_ac)
    have "(\<Sum>p\<in>UNIV. T p * cnj (T p)) = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. T (p, q) * cnj (T (p, q)))" by (rule sum_pair)
    also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. \<Sum>m\<in>UNIV. \<Sum>m'\<in>UNIV. (s m $ fst p * s m $ snd p * cnj (s m' $ fst p * s m' $ snd p)) * cnj (s m $ fst q * s m $ snd q * cnj (s m' $ fst q * s m' $ snd q)))"
      unfolding T_def prod.case_eq_if fst_conv snd_conv cnj_sum sum_product by (intro sum.cong refl) (simp add: mult_ac)
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>m'\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (s m $ fst p * s m $ snd p * cnj (s m' $ fst p * s m' $ snd p)) * cnj (s m $ fst q * s m $ snd q * cnj (s m' $ fst q * s m' $ snd q)))"
      by (subst sum_rotate[symmetric], rule sum.cong[OF refl], subst sum_rotate[symmetric]) (rule refl)
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>m'\<in>UNIV. (cinner (s m') (s m) * cinner (s m') (s m)) * cnj (cinner (s m') (s m) * cinner (s m') (s m)))"
    proof (intro sum.cong refl)
      fix m m'
      let ?g = "\<lambda>p. s m $ fst p * s m $ snd p * cnj (s m' $ fst p * s m' $ snd p)"
      have g: "(\<Sum>p\<in>UNIV. ?g p) = cinner (s m') (s m) * cinner (s m') (s m)" unfolding sum_pair[of ?g] fst_conv snd_conv by (rule sq)
      have "(\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. ?g p * cnj (?g q)) = (\<Sum>p\<in>UNIV. ?g p) * cnj (\<Sum>q\<in>UNIV. ?g q)" unfolding cnj_sum sum_product ..
      thus "(\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. ?g p * cnj (?g q)) = (cinner (s m') (s m) * cinner (s m') (s m)) * cnj (cinner (s m') (s m) * cinner (s m') (s m))" unfolding g .
    qed
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>m'\<in>UNIV. of_real ((cmod (cinner (s m) (s m')))\<^sup>2 * (cmod (cinner (s m) (s m')))\<^sup>2))"
      unfolding of_real_mult complex_norm_square cinner_commute[symmetric] complex_cnj_mult by (simp only: mult_ac)
    finally show ?thesis .
  qed
  have ES: "(\<Sum>p\<in>UNIV. f p * E p) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. f ((i, j), (i, j)) + f ((i, j), (j, i)))" for f :: "('d \<times> 'd) \<times> ('d \<times> 'd) \<Rightarrow> complex"
  proof -
    have "(\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. f ((i, j), (k, l)) * E ((i, j), (k, l))) = f ((i, j), (i, j)) + f ((i, j), (j, i))" for i j
    proof -
      have "f ((i, j), (k, l)) * E ((i, j), (k, l)) = (if i = k then (if j = l then f ((i, j), (k, l)) else 0) else 0) + (if j = k then (if i = l then f ((i, j), (k, l)) else 0) else 0)" for k l
        by (simp add: E_def)
      moreover have "(\<Sum>l\<in>UNIV. if P then h l else 0) = (if P then (\<Sum>l\<in>UNIV. h l) else 0)" for P and h :: "'d \<Rightarrow> complex" by simp
      ultimately show ?thesis by (simp add: sum.distrib)
    qed
    thus ?thesis unfolding sum_pair by simp
  qed
  have EE: "(\<Sum>p\<in>UNIV. E p * E p) = of_real (2 * ?d * ?d + 2 * ?d)"
  proof -
    have "E ((i, j), (i, j)) + E ((i, j), (j, i)) = 2 + (if i = j then 2 else 0)" for i j by (simp add: E_def)
    thus ?thesis unfolding ES by (simp add: sum.distrib algebra_simps)
  qed
  have TE: "(\<Sum>p\<in>UNIV. T p * E p) = of_real (2 * ?d * ?d)"
  proof -
    have "(\<Sum>p\<in>UNIV. T p * E p) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>m\<in>UNIV. 2 * ((cnj (s m $ i) * s m $ i) * (cnj (s m $ j) * s m $ j)))"
      unfolding ES unfolding T_def prod.case sum.distrib[symmetric] by (intro sum.cong refl) (simp add: mult_ac)
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. 2 * ((cnj (s m $ i) * s m $ i) * (cnj (s m $ j) * s m $ j)))" by (rule sum_rotate[symmetric])
    also have "\<dots> = (\<Sum>m\<in>(UNIV :: ('d \<times> 'd) set). 2 * (cinner (s m) (s m) * cinner (s m) (s m)))"
      unfolding cinner_def sum_product by (simp only: sum_distrib_left)
    finally show ?thesis unfolding n by simp
  qed
  have Er: "cnj (E p) = E p" for p
  proof -
    have "cnj (if P then 1 else 0) = (if P then 1 else 0)" for P by simp
    thus ?thesis unfolding E_def prod.case_eq_if complex_cnj_add by (simp only:)
  qed
  have TT': "(\<Sum>p\<in>UNIV. T p * cnj (T p)) = of_real (?d * ?d * (?d * ?d) / (?d + 1)\<^sup>2 + ?d * ?d * (1 - 1 / (?d + 1)\<^sup>2))"
  proof -
    have "(cmod (cinner (s m) (s m')))\<^sup>2 * (cmod (cinner (s m) (s m')))\<^sup>2 = 1 / (?d + 1)\<^sup>2 + (if m = m' then 1 - 1 / (?d + 1)\<^sup>2 else 0)" for m m'
      using o[of m m'] n[of m] by (cases "m = m'") (simp_all add: power2_eq_square)
    hence "of_real ((cmod (cinner (s m) (s m')))\<^sup>2 * (cmod (cinner (s m) (s m')))\<^sup>2) = complex_of_real (1 / (?d + 1)\<^sup>2) + (if m = m' then of_real (1 - 1 / (?d + 1)\<^sup>2) else 0)" for m m'
      by (cases "m = m'") (simp_all only: simp_thms if_True if_False of_real_add of_real_0)
    hence "(\<Sum>p\<in>UNIV. T p * cnj (T p)) = (\<Sum>m\<in>(UNIV :: ('d \<times> 'd) set). \<Sum>m'\<in>(UNIV :: ('d \<times> 'd) set). complex_of_real (1 / (?d + 1)\<^sup>2) + (if m = m' then of_real (1 - 1 / (?d + 1)\<^sup>2) else 0))"
      unfolding TT by (simp only:)
    also have "\<dots> = of_nat (CARD('d) * CARD('d)) * (of_nat (CARD('d) * CARD('d)) * complex_of_real (1 / (?d + 1)\<^sup>2)) + of_nat (CARD('d) * CARD('d)) * of_real (1 - 1 / (?d + 1)\<^sup>2)"
      unfolding sum.distrib sum.delta'[OF finite_class.finite_UNIV] sum_constant card_prod by (simp only: UNIV_I if_True sum_constant card_prod)
    also have "\<dots> = of_real (?d * ?d * (?d * ?d) / (?d + 1)\<^sup>2 + ?d * ?d * (1 - 1 / (?d + 1)\<^sup>2))" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have Z: "T p - of_real c * E p = 0" for p
  proof (rule sum_cmod_sq_zero[where T = "\<lambda>p. T p - of_real c * E p"])
    have "(\<Sum>p\<in>UNIV. (T p - of_real c * E p) * cnj (T p - of_real c * E p))
        = (\<Sum>p\<in>UNIV. T p * cnj (T p)) - of_real c * (\<Sum>p\<in>UNIV. T p * E p) - of_real c * cnj (\<Sum>p\<in>UNIV. T p * E p) + of_real c * of_real c * (\<Sum>p\<in>UNIV. E p * E p)"
      unfolding cnj_sum sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric]
      by (intro sum.cong refl) (simp add: Er algebra_simps)
    also have "\<dots> = of_real (?d * ?d * (?d * ?d) / (?d + 1)\<^sup>2 + ?d * ?d * (1 - 1 / (?d + 1)\<^sup>2) - c * (2 * ?d * ?d) - c * (2 * ?d * ?d) + c * c * (2 * ?d * ?d + 2 * ?d))"
      unfolding TT' TE EE complex_cnj_complex_of_real by (simp only: of_real_add of_real_diff of_real_mult)
    also have "?d * ?d * (?d * ?d) / (?d + 1)\<^sup>2 + ?d * ?d * (1 - 1 / (?d + 1)\<^sup>2) - c * (2 * ?d * ?d) - c * (2 * ?d * ?d) + c * c * (2 * ?d * ?d + 2 * ?d) = 0"
    proof -
      have "D * D * (D * D) / (D + 1)\<^sup>2 + D * D * (1 - 1 / (D + 1)\<^sup>2) - D / (D + 1) * (2 * D * D) - D / (D + 1) * (2 * D * D) + D / (D + 1) * (D / (D + 1)) * (2 * D * D + 2 * D) = 0"
        if "0 < D" for D :: real
      proof -
        define v where "v = 1 / (D + 1)"
        have v: "v * (D + 1) = 1" unfolding v_def using that by simp
        have "x / (D + 1)\<^sup>2 = x * (v * v)" "D / (D + 1) = D * v" for x unfolding v_def by (simp_all add: power2_eq_square)
        note e = this
        have "D * D * (D * D) * (v * v) + D * D * (1 - 1 * (v * v)) - D * v * (2 * D * D) - D * v * (2 * D * D) + D * v * (D * v) * (2 * D * D + 2 * D) = 0" using v by algebra
        thus ?thesis unfolding e .
      qed
      from this[OF d0] show ?thesis unfolding c_def .
    qed
    finally show "(\<Sum>p\<in>UNIV. (T p - of_real c * E p) * cnj (T p - of_real c * E p)) = 0" by simp
  qed
  have "(\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ l))) = T ((i, j), (k, l))" unfolding T_def prod.case by (simp add: mult_ac)
  also have "\<dots> = of_real c * E ((i, j), (k, l))" using Z by simp
  finally have "(?d + 1) *\<^sub>R (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ l))) = of_real ((?d + 1) * c) * E ((i, j), (k, l))"
    by (simp add: scaleR_conv_of_real)
  also have "(?d + 1) * c = ?d" unfolding c_def using d0 by simp
  finally show ?thesis by (simp add: E_def)
qed

text \<open>Families of $d^2$ unit vectors with $\sum_kx_kx_k^*=dI$.\<close>

definition unit_tight_frames :: "('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) set" where
  "unit_tight_frames = {x. (\<forall>k. cinner (x k) (x k) = 1) \<and> (\<Sum>k\<in>UNIV. outer (x k) (x k)) = mat (of_nat CARD('d))}"

lemma sic_tight:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s"
  shows "s \<in> unit_tight_frames"
proof -
  let ?d = "real CARD('d)"
  have n: "(\<Sum>j\<in>UNIV. s m $ j * cnj (s m $ j)) = 1" for m
  proof -
    have "cinner (s m) (s m) = 1" using S unfolding sic_def by blast
    thus ?thesis unfolding cinner_def by (simp add: mult.commute)
  qed
  have "(\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k)) = (if i = k then of_nat CARD('d) else 0)" for i k
  proof -
    have "(?d + 1) *\<^sub>R (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k)) = (?d + 1) *\<^sub>R (\<Sum>m\<in>UNIV. \<Sum>j\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ j)))"
      unfolding sum_distrib_left[symmetric] n by simp
    also have "\<dots> = (\<Sum>j\<in>UNIV. (?d + 1) *\<^sub>R (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ j))))"
      unfolding scaleR_sum_right[symmetric] by (subst sum.swap) (rule refl)
    also have "\<dots> = (\<Sum>j\<in>UNIV. of_nat CARD('d) * ((if i = k then 1 else 0) + (if i = j then (if j = k then 1 else 0) else 0)))"
      unfolding sic_identity[OF S] by (intro sum.cong refl) simp
    also have "\<dots> = (?d + 1) *\<^sub>R (if i = k then of_nat CARD('d) else 0)"
      unfolding sum_distrib_left[symmetric] sum.distrib by (simp add: scaleR_conv_of_real algebra_simps)
    finally show ?thesis by (subst (asm) scaleR_cancel_left) (simp add: add_nonneg_eq_0_iff)
  qed
  thus ?thesis using S unfolding unit_tight_frames_def sic_def by (simp add: vec_eq_iff outer_def mat_def)
qed

lemma basis_tight:
  "(\<lambda>k. axis (fst k) 1 :: complex ^ 'd::finite) \<in> unit_tight_frames" "(\<lambda>k. axis (snd k) 1 :: complex ^ 'd::finite) \<in> unit_tight_frames"
proof -
  have a: "axis a 1 $ i * cnj (axis a 1 $ j) = (if a = i then (if i = j then 1 else 0) else 0 :: complex)" for a i j :: 'd by (simp add: axis_def)
  have n: "cinner (axis a 1) (axis a 1) = (1 :: complex)" for a :: 'd unfolding cinner_def mult.commute[of "cnj _"] a by simp
  show "(\<lambda>k. axis (fst k) 1 :: complex ^ 'd::finite) \<in> unit_tight_frames" "(\<lambda>k. axis (snd k) 1 :: complex ^ 'd::finite) \<in> unit_tight_frames"
    unfolding unit_tight_frames_def by (simp_all add: n vec_eq_iff outer_def mat_def a sum_pair sum_distrib_left[symmetric])
qed

text \<open>The fourth-order sums of a family determine the map.\<close>

lemma kraus_map_of_sums:
  fixes x y :: "'m::finite \<Rightarrow> complex ^ 'd::finite"
  assumes H: "\<And>i j k l. (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l))) = of_real c * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))"
  shows "kraus_map (\<lambda>m. outer (x m) (y m)) X = c *\<^sub>R depolarizing_map t X"
proof -
  have "kraus_map (\<lambda>m. outer (x m) (y m)) X $ i $ k = (c *\<^sub>R depolarizing_map t X) $ i $ k" for i k
  proof -
    have "kraus_map (\<lambda>m. outer (x m) (y m)) X $ i $ k = (\<Sum>m\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. X $ a $ b * (x m $ i * cnj (x m $ k) * (y m $ b * cnj (y m $ a))))"
      unfolding kraus_map_def sum_component by (intro sum.cong refl) (simp add: matrix_matrix_mult_def adj_def outer_def sum_distrib_right sum_distrib_left mult_ac)
    also have "\<dots> = (\<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. X $ a $ b * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ b * cnj (y m $ a))))"
      unfolding sum_distrib_left by (rule sum_rotate)
    also have "\<dots> = (\<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. (if b = a then (if i = k then of_real c * X $ a $ b else 0) else 0) + (if i = a then (if b = k then of_real (c * t) * X $ a $ b else 0) else 0))"
      unfolding H by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (if i = k then of_real c * trace X else 0) + of_real (c * t) * X $ i $ k"
      unfolding sum.distrib by (simp add: trace_def sum_distrib_left)
    finally show ?thesis by (simp add: depolarizing_map_def mat_def) (simp add: scaleR_conv_of_real algebra_simps)
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma rank_of_family:
  fixes A :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "\<And>k. \<exists>x y. A k = outer x y"
  shows "entanglement_breaking_rank (kraus_map A) \<le> CARD('d) * CARD('d)"
proof -
  obtain ms :: "('d \<times> 'd) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[OF finite_class.finite_UNIV] by blast
  have "rank_one_kraus (kraus_map A) (map A ms)"
    unfolding rank_one_kraus_def kraus_map_def using assms by (simp add: o_def ms(1)[symmetric] sum.distinct_set_conv_list[OF ms(2)])
  moreover have "length (map A ms) = CARD('d) * CARD('d)" using distinct_card[OF ms(2)] unfolding ms(1) by simp
  ultimately show ?thesis unfolding entanglement_breaking_rank_def by (intro Least_le) blast
qed

text \<open>The set of these families is path connected by a theorem of Cahill, Mixon, and Strawn.  It is an assumption here.\<close>

theorem channel_path:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s" and connected: "path_connected (unit_tight_frames :: ('d \<times> 'd \<Rightarrow> complex ^ 'd) set)"
  shows "\<exists>A :: real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. (\<forall>k. continuous_on {0..1} (\<lambda>r. A r k)) \<and>
    (\<forall>r\<in>{0..1}. channel (A r) \<and> unital (A r) \<and> (\<forall>k. \<exists>x y. A r k = outer x y) \<and> entanglement_breaking_rank (kraus_map (A r)) \<le> CARD('d) * CARD('d)) \<and>
    (\<forall>X. kraus_map (A 0) X = (1 / real CARD('d)) *\<^sub>R depolarizing_map 0 X) \<and>
    (\<forall>X. kraus_map (A 1) X = (1 / (real CARD('d) + 1)) *\<^sub>R depolarizing_map 1 X)"
proof -
  let ?d = "real CARD('d)" and ?F = "unit_tight_frames :: ('d \<times> 'd \<Rightarrow> complex ^ 'd) set"
  have d0: "0 < ?d" by simp
  obtain p where p: "path p" "path_image p \<subseteq> ?F" "pathstart p = (\<lambda>k. axis (fst k) 1)" "pathfinish p = s"
    using connected basis_tight(1) sic_tight[OF S] unfolding path_connected_def by blast
  obtain q where q: "path q" "path_image q \<subseteq> ?F" "pathstart q = (\<lambda>k. axis (snd k) 1)" "pathfinish q = s"
    using connected basis_tight(2) sic_tight[OF S] unfolding path_connected_def by blast
  define c where "c = 1 / sqrt ?d"
  have cc: "c * c = 1 / ?d" unfolding c_def using d0 by (simp add: real_sqrt_mult[symmetric])
  define A where "A r k = outer (c *\<^sub>R p r k) (q r k)" for r k
  have cont: "continuous_on {0..1} (\<lambda>r. A r k)" for k
  proof -
    have "continuous_on {0..1} (\<lambda>r. p r k)" "continuous_on {0..1} (\<lambda>r. q r k)"
      using p(1) q(1) unfolding path_def by (auto intro: continuous_on_product_then_coordinatewise)
    thus ?thesis unfolding A_def outer_def by (intro continuous_on_vec_lambda continuous_intros)
  qed
  have AA: "adj (A r k) ** A r k = (1 / ?d) *\<^sub>R outer (q r k) (q r k)" "A r k ** adj (A r k) = (1 / ?d) *\<^sub>R outer (p r k) (p r k)" if r: "r \<in> {0..1}" for r k
  proof -
    have "p r \<in> ?F" "q r \<in> ?F" using p(2) q(2) r unfolding path_image_def by blast+
    hence n: "cinner (p r k) (p r k) = 1" "cinner (q r k) (q r k) = 1" unfolding unit_tight_frames_def by blast+
    have "cinner (c *\<^sub>R p r k) (c *\<^sub>R p r k) = of_real (c * c) * cinner (p r k) (p r k)"
      unfolding cinner_def sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[where 'a = complex] mult_ac)
    hence nc: "cinner (c *\<^sub>R p r k) (c *\<^sub>R p r k) = of_real (1 / ?d)" unfolding cc n by simp
    show "adj (A r k) ** A r k = (1 / ?d) *\<^sub>R outer (q r k) (q r k)"
      unfolding A_def adj_outer outer_mult_outer nc by (simp add: vec_eq_iff scaleR_conv_of_real[where 'a = complex])
    have "outer (c *\<^sub>R p r k) (c *\<^sub>R p r k) = (c * c) *\<^sub>R outer (p r k) (p r k)"
    proof -
      have "(c *\<^sub>R z) * cnj (c *\<^sub>R w) = (c * c) *\<^sub>R (z * cnj w)" for z w :: complex by (simp add: complex_eq_iff algebra_simps)
      thus ?thesis unfolding vec_eq_iff outer_def vec_lambda_beta vector_scaleR_component by blast
    qed
    thus "A r k ** adj (A r k) = (1 / ?d) *\<^sub>R outer (p r k) (p r k)"
      unfolding A_def adj_outer outer_mult_outer n cc by (simp add: vec_eq_iff)
  qed
  have mats: "(1 / ?d) *\<^sub>R (mat (of_nat CARD('d)) :: complex ^ 'd ^ 'd) = mat 1" by (simp add: vec_eq_iff mat_def scaleR_conv_of_real[where 'a = complex])
  have ch: "channel (A r)" and un: "unital (A r)" if r: "r \<in> {0..1}" for r
  proof -
    have "p r \<in> ?F" "q r \<in> ?F" using p(2) q(2) r unfolding path_image_def by blast+
    hence "(\<Sum>k\<in>UNIV. outer (p r k) (p r k)) = mat (of_nat CARD('d))" "(\<Sum>k\<in>UNIV. outer (q r k) (q r k)) = mat (of_nat CARD('d))"
      unfolding unit_tight_frames_def by blast+
    thus "channel (A r)" "unital (A r)"
      unfolding channel_def unital_def kraus_map_def matrix_mul_rid AA[OF r] scaleR_sum_right[symmetric] by (simp_all only: mats)
  qed
  have start: "kraus_map (A 0) X = (1 / ?d) *\<^sub>R depolarizing_map 0 X" for X
    unfolding A_def
  proof (rule kraus_map_of_sums)
    fix i j k l :: 'd
    have "p 0 = (\<lambda>k. axis (fst k) 1)" "q 0 = (\<lambda>k. axis (snd k) 1)" using p(3) q(3) unfolding pathstart_def .
    hence "(\<Sum>m\<in>UNIV. (c *\<^sub>R p 0 m) $ i * cnj ((c *\<^sub>R p 0 m) $ k) * (q 0 m $ j * cnj (q 0 m $ l)))
        = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if b = j then (if a = i then (if i = k \<and> j = l then of_real (c * c) else 0) else 0) else 0)"
      unfolding sum_pair by (intro sum.cong refl) (simp add: axis_def scaleR_conv_of_real[where 'a = complex])
    also have "\<dots> = (if i = k \<and> j = l then of_real (c * c) else 0)" by simp
    finally show "(\<Sum>m\<in>UNIV. (c *\<^sub>R p 0 m) $ i * cnj ((c *\<^sub>R p 0 m) $ k) * (q 0 m $ j * cnj (q 0 m $ l)))
        = of_real (1 / ?d) * ((if i = k \<and> j = l then 1 else 0) + of_real 0 * (if i = l \<and> j = k then 1 else 0))"
      unfolding cc by simp
  qed
  have final: "kraus_map (A 1) X = (1 / (?d + 1)) *\<^sub>R depolarizing_map 1 X" for X
    unfolding A_def
  proof (rule kraus_map_of_sums)
    fix i j k l :: 'd
    define Z where "Z = (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ l)))"
    define e where "e = (if i = k \<and> j = l then 1 else 0) + (if i = l \<and> j = k then 1 else 0 :: complex)"
    have "p 1 = s" "q 1 = s" using p(4) q(4) unfolding pathfinish_def .
    hence "(\<Sum>m\<in>UNIV. (c *\<^sub>R p 1 m) $ i * cnj ((c *\<^sub>R p 1 m) $ k) * (q 1 m $ j * cnj (q 1 m $ l))) = of_real (c * c) * Z"
      unfolding Z_def sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[where 'a = complex] mult_ac)
    also have "\<dots> = of_real (1 / (?d + 1)) * e"
    proof -
      have "of_real (?d + 1) * Z = of_real ?d * e" using sic_identity[OF S, of i k j l] unfolding Z_def e_def by (simp add: scaleR_conv_of_real)
      moreover have "of_real (?d + 1) \<noteq> (0 :: complex)" "of_real ?d \<noteq> (0 :: complex)" using d0 unfolding of_real_eq_0_iff by linarith+
      ultimately show ?thesis unfolding cc of_real_divide of_real_1 by (simp add: divide_simps mult.commute del: of_real_add of_real_of_nat_eq)
    qed
    finally show "(\<Sum>m\<in>UNIV. (c *\<^sub>R p 1 m) $ i * cnj ((c *\<^sub>R p 1 m) $ k) * (q 1 m $ j * cnj (q 1 m $ l)))
        = of_real (1 / (?d + 1)) * ((if i = k \<and> j = l then 1 else 0) + of_real 1 * (if i = l \<and> j = k then 1 else 0))"
      unfolding e_def by simp
  qed
  have one: "\<exists>x y. A r k = outer x y" for r k unfolding A_def by blast
  show ?thesis by (rule exI[of _ A]) (intro conjI allI ballI cont ch un one rank_of_family start final; assumption)
qed

end

theory Channel_Paths
  imports Limit_At_One Dimension_Four_Powers Rank_Bounds Almost_Every_Unitary All_Channels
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

lemma sic_tight:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s"
  shows "(\<Sum>k\<in>UNIV. outer (s k) (s k)) = mat (of_nat CARD('d))"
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
  thus ?thesis by (simp add: vec_eq_iff outer_def mat_def)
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

subsection \<open>Paths of unitary matrices\<close>

lemma continuous_det:
  fixes M :: "real \<Rightarrow> complex ^ 'n::finite ^ 'n"
  assumes "\<And>i j. continuous_on S (\<lambda>r. M r $ i $ j)"
  shows "continuous_on S (\<lambda>r. det (M r))"
  unfolding matrix_det_def by (intro continuous_intros assms)

lemma unitary_path:
  fixes U :: "complex ^ 'n::finite ^ 'n"
  assumes U: "adj U ** U = mat 1"
  shows "\<exists>V c. cnj c * c = 1 \<and> V 0 = mat 1 \<and> V 1 = mscale c U \<and> (\<forall>r. adj (V r) ** V r = mat 1) \<and>
    (\<forall>i j. continuous_on UNIV (\<lambda>r :: real. V r $ i $ j))"
proof -
  obtain X c where c: "cnj c * c = 1" "cayley (X - adj X) = mscale c U" using cayley_surjective[OF U] by blast
  define K where "K r = mscale (of_real r) (X - adj X)" for r
  have sk: "adj (K r) = - K r" for r by (simp add: K_def adj_def vec_eq_iff algebra_simps)
  have K0: "K 0 = 0" "K 1 = X - adj X" by (simp_all add: K_def vec_eq_iff)
  have k: "continuous_on UNIV (\<lambda>r. (mat 1 + K r) $ i $ j)" "continuous_on UNIV (\<lambda>r. (mat 1 - K r) $ i $ j)" for i j
    unfolding K_def by (simp_all, (intro continuous_intros)+)
  have ad: "continuous_on UNIV (\<lambda>r. adjugate (mat 1 - K r) $ i $ j)" for i j
  proof -
    have "continuous_on UNIV (\<lambda>r. if b = i then (if a = j then 1 else 0) else (mat 1 - K r) $ a $ b)" for a b
    proof (cases "b = i")
      case False thus ?thesis using k(2)[of a b] by (simp only: if_False)
    qed simp
    thus ?thesis unfolding adjugate_def vec_lambda_beta by (intro continuous_det) (simp only: vec_lambda_beta)
  qed
  have "continuous_on UNIV (\<lambda>r. cayley (K r) $ i $ j)" for i j
  proof -
    have "continuous_on UNIV (\<lambda>r. 1 / det (mat 1 - K r) * (\<Sum>l\<in>UNIV. (mat 1 + K r) $ i $ l * adjugate (mat 1 - K r) $ l $ j))"
      by (intro continuous_on_mult continuous_on_divide continuous_on_const continuous_on_sum continuous_det k ad ballI skew_invertible sk)
    thus ?thesis unfolding cayley_def mscale_entry matrix_matrix_mult_def vec_lambda_beta .
  qed
  moreover have "cayley (K 0) = mat 1" unfolding K0 by (rule cayley_eqI) simp_all
  moreover have "adj (cayley (K r)) ** cayley (K r) = mat 1" for r by (rule unitary_cayley[OF sk])
  ultimately show ?thesis using c K0 by (intro exI[of _ "\<lambda>r. cayley (K r)"] exI[of _ c]) simp
qed

text \<open>Families with $\sum_kz_kz_k^*=I$ are joined to the family $z_{ij}=\delta_{ij}e_i$, up to one phase.\<close>

lemma tight_family_path:
  fixes z :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes z: "(\<Sum>k\<in>UNIV. outer (z k) (z k)) = mat 1"
  shows "\<exists>w c. cnj c * c = 1 \<and> (\<forall>k. w 0 k = (if fst k = snd k then axis (fst k) 1 else 0)) \<and> (\<forall>k. w 1 k = c *s z k) \<and>
    (\<forall>r. (\<Sum>k\<in>UNIV. outer (w r k) (w r k)) = mat 1) \<and> (\<forall>k. continuous_on UNIV (\<lambda>r :: real. w r k))"
proof -
  have zz: "(\<Sum>k\<in>UNIV. z k $ i * cnj (z k $ j)) = (if i = j then 1 else 0)" for i j
    using arg_cong[OF z, of "\<lambda>M. M $ i $ j"] by (simp add: outer_def mat_def)
  define v where "v p = (\<chi> k. cnj (z k $ fst p))" for p :: "'d \<times> 'd"
  have "cinner (v p) (v q) = (if p = q then 1 else 0)" if "p \<in> {p. fst p = snd p}" "q \<in> {p. fst p = snd p}" for p q
  proof -
    have "cinner (v p) (v q) = (if fst p = fst q then 1 else 0)" using zz[of "fst p" "fst q"] by (simp add: cinner_def v_def)
    thus ?thesis using that by (auto simp: prod_eq_iff)
  qed
  from unitary_completion[of "{p. fst p = snd p}" v, OF this] obtain B :: "complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)"
    where B: "adj B ** B = mat 1" "\<And>p. fst p = snd p \<Longrightarrow> B *v axis p 1 = v p" by auto
  have "adj (adj B) ** adj B = mat 1" using B(1) matrix_left_right_inverse[of "adj B" B] by simp
  from unitary_path[OF this] obtain V c where c: "cnj c * c = 1" and V: "V 0 = mat 1" "V 1 = mscale c (adj B)"
    "\<And>r. adj (V r) ** V r = mat 1" "\<And>i j. continuous_on UNIV (\<lambda>r :: real. V r $ i $ j)" by blast
  define w where "w r k = (\<chi> i. V r $ (i, i) $ k)" for r k
  have "B $ k $ (i, i) = cnj (z k $ i)" for i k
    using arg_cong[OF B(2)[of "(i, i)"], of "\<lambda>x. x $ k"] unfolding axis_entry(2) by (simp add: v_def)
  hence w1: "w 1 k = c *s z k" for k by (simp add: w_def V(2) vec_eq_iff adj_def)
  have w0: "w 0 k = (if fst k = snd k then axis (fst k) 1 else 0)" for k
    by (cases k) (auto simp: w_def V(1) vec_eq_iff mat_def axis_def)
  have "(\<Sum>k\<in>UNIV. outer (w r k) (w r k)) = mat 1" for r
  proof -
    have "V r ** adj (V r) = mat 1" using V(3)[of r] matrix_left_right_inverse[of "adj (V r)" "V r"] by simp
    hence "(V r ** adj (V r)) $ (i, i) $ (j, j) = (if i = j then 1 else 0)" for i j by (simp add: mat_def)
    thus ?thesis by (simp add: vec_eq_iff outer_def w_def mat_def matrix_matrix_mult_def adj_def)
  qed
  moreover have "continuous_on UNIV (\<lambda>r. w r k)" for k unfolding w_def by (intro continuous_on_vec_lambda V(4))
  ultimately show ?thesis using c w0 w1 by blast
qed

subsection \<open>Kraus operators $zz^*/\|z\|$\<close>

definition scaled_projection :: "complex ^ 'd \<Rightarrow> complex ^ 'd::finite ^ 'd" where
  "scaled_projection z = outer ((1 / norm z) *\<^sub>R z) z"

lemma outer_scaleR: "outer (r *\<^sub>R x) y = r *\<^sub>R outer x y" "outer x (r *\<^sub>R y) = r *\<^sub>R outer x y" for x y :: "complex ^ 'd::finite"
  by (simp_all add: outer_def vec_eq_iff scaleR_conv_of_real[where 'a = complex] mult_ac)

lemma adj_scaleR: "adj (r *\<^sub>R A) = r *\<^sub>R adj A" for A :: "complex ^ 'd::finite ^ 'd"
  by (simp add: adj_def vec_eq_iff scaleR_conv_of_real[where 'a = complex])

lemma scaled_projection_square:
  "adj (scaled_projection z) ** scaled_projection z = outer z z" "scaled_projection z ** adj (scaled_projection z) = outer z z"
proof -
  have a: "adj (scaled_projection z) = scaled_projection z" unfolding scaled_projection_def outer_scaleR adj_scaleR adj_outer ..
  have "scaled_projection z ** scaled_projection z = mscale (of_real (1 / norm z * (norm z)\<^sup>2)) (outer ((1 / norm z) *\<^sub>R z) z)"
    unfolding scaled_projection_def outer_mult_outer cinner_scaled cinner_self_norm of_real_mult ..
  also have "\<dots> = outer z z" unfolding outer_scaleR by (cases "z = 0") (simp_all add: vec_eq_iff outer_def scaleR_conv_of_real[where 'a = complex] power2_eq_square)
  finally show "adj (scaled_projection z) ** scaled_projection z = outer z z" "scaled_projection z ** adj (scaled_projection z) = outer z z"
    unfolding a by blast+
qed

lemma norm_one: "cinner v v = 1 \<Longrightarrow> norm v = 1"
proof -
  assume "cinner v v = 1"
  hence "complex_of_real ((norm v)\<^sup>2) = of_real 1" unfolding cinner_self_norm by (simp only: of_real_1)
  hence "(norm v)\<^sup>2 = 1" unfolding of_real_eq_iff .
  thus "norm v = 1" using norm_ge_zero[of v] by (auto simp: power2_eq_1_iff)
qed

lemma scaled_projection_phase:
  assumes c: "cnj c * c = 1"
  shows "scaled_projection (c *s z) = scaled_projection z"
proof -
  have "complex_of_real ((norm (c *s z))\<^sup>2) = of_real ((norm z)\<^sup>2)"
  proof -
    have "cinner (c *s z) (c *s z) = (cnj c * c) * cinner z z" unfolding cinner_def sum_distrib_left by (intro sum.cong refl) (simp add: mult_ac)
    thus ?thesis unfolding c cinner_self_norm by simp
  qed
  hence n: "norm (c *s z) = norm z" unfolding of_real_eq_iff by simp
  have "outer (c *s z) (c *s z) = mscale (cnj c * c) (outer z z)" by (simp add: outer_def vec_eq_iff mult_ac)
  thus ?thesis unfolding scaled_projection_def outer_scaleR n c by (simp add: vec_eq_iff)
qed

lemma scaled_projection_continuous: "continuous_on UNIV (scaled_projection :: complex ^ 'd::finite \<Rightarrow> _)"
proof -
  have "isCont (\<lambda>z :: complex ^ 'd. scaled_projection z $ i $ j) z" for i j z
  proof (cases "z = 0")
    case False
    thus ?thesis unfolding isCont_def scaled_projection_def outer_def vec_lambda_beta vector_scaleR_component
      by (intro tendsto_intros) simp
  next
    case True
    have "norm (scaled_projection x $ i $ j) \<le> norm x" for x :: "complex ^ 'd"
    proof (cases "x = 0")
      case False
      have "norm (x $ i) * norm (x $ j) \<le> norm x * norm x" by (intro mult_mono Finite_Cartesian_Product.norm_nth_le) simp_all
      hence "norm (x $ i) * norm (x $ j) / norm x \<le> norm x" using False by (simp add: pos_divide_le_eq)
      thus ?thesis by (simp add: scaled_projection_def outer_def norm_mult)
    qed (simp add: scaled_projection_def outer_def)
    hence b: "\<forall>\<^sub>F x in at 0. norm (scaled_projection x $ i $ j) \<le> norm x" by (intro always_eventually allI)
    have "((\<lambda>x :: complex ^ 'd. norm x) \<longlongrightarrow> 0) (at 0)" using tendsto_norm[OF tendsto_ident_at[of "0 :: complex ^ 'd" UNIV]] by simp
    from Lim_null_comparison[OF b this] have "((\<lambda>x :: complex ^ 'd. scaled_projection x $ i $ j) \<longlongrightarrow> 0) (at 0)" .
    thus ?thesis unfolding True isCont_def by (simp add: scaled_projection_def outer_def)
  qed
  hence "continuous_on UNIV (\<lambda>z :: complex ^ 'd. \<chi> i j. scaled_projection z $ i $ j)"
    by (intro continuous_on_vec_lambda continuous_at_imp_continuous_on) blast
  thus ?thesis by simp
qed

subsection \<open>The path\<close>

text \<open>The Kraus operators $\sqrt{p_{ij}}\,e_ie_j^*$ with a doubly stochastic matrix $p$ join $\Phi_0/d$ to the map with the
operators $e_ie_i^*$.  The operators $z_kz_k^*/\|z_k\|$ with $\sum_kz_kz_k^*=I$ join this map to $\Phi_1/(d+1)$.\<close>

lemma classical_part:
  fixes p :: "'d::finite \<times> 'd \<Rightarrow> real"
  assumes p: "\<And>k. 0 \<le> p k" "\<And>i. (\<Sum>j\<in>UNIV. p (i, j)) = 1" "\<And>j. (\<Sum>i\<in>UNIV. p (i, j)) = 1"
  shows "channel (\<lambda>k. outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1))" "unital (\<lambda>k. outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1))"
proof -
  have n: "cinner (axis a 1) (axis a 1) = (1 :: complex)" for a :: 'd unfolding axis_entry(1) by (simp add: axis_def)
  have e: "outer (axis a 1) (axis a 1) $ i $ j = (if a = i then (if i = j then 1 else 0) else 0 :: complex)" for a i j :: 'd by (simp add: outer_def axis_def)
  have AA: "adj (outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1)) ** outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1) = mscale (of_real (p k)) (outer (axis (snd k) 1) (axis (snd k) 1))"
    "outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1) ** adj (outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1)) = mscale (of_real (p k)) (outer (axis (fst k) 1) (axis (fst k) 1))" for k
  proof -
    have s: "complex_of_real (sqrt (p k)) * of_real (sqrt (p k)) = of_real (p k)" unfolding of_real_mult[symmetric] using p(1)[of k] by simp
    show "adj (outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1)) ** outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1) = mscale (of_real (p k)) (outer (axis (snd k) 1) (axis (snd k) 1))"
      unfolding adj_outer outer_mult_outer cinner_scaled n mult_1_right s ..
    show "outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1) ** adj (outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1)) = mscale (of_real (p k)) (outer (axis (fst k) 1) (axis (fst k) 1))"
      unfolding adj_outer outer_mult_outer n unfolding outer_scaleR using s p(1)[of k] by (simp add: vec_eq_iff scaleR_conv_of_real[where 'a = complex] mult.assoc[symmetric])
  qed
  have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. mscale (of_real (p (i, j))) (outer (axis j 1) (axis j 1))) $ a $ b = (mat 1 :: complex ^ 'd ^ 'd) $ a $ b" for a b
    by (subst sum.swap) (simp add: e sum_distrib_right[symmetric] of_real_sum[symmetric] p(3) mat_def if_distrib cong: if_cong)
  moreover have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. mscale (of_real (p (i, j))) (outer (axis i 1) (axis i 1))) $ a $ b = (mat 1 :: complex ^ 'd ^ 'd) $ a $ b" for a b
    by (simp add: e sum_distrib_right[symmetric] of_real_sum[symmetric] p(2) mat_def if_distrib cong: if_cong)
  ultimately show "channel (\<lambda>k. outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1))" "unital (\<lambda>k. outer (sqrt (p k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1))"
    unfolding channel_def unital_def kraus_map_def matrix_mul_rid AA sum_over_pairs fst_conv snd_conv vec_eq_iff by blast+
qed

theorem channel_path:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s"
  shows "\<exists>A :: real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. (\<forall>k. continuous_on {0..1} (\<lambda>r. A r k)) \<and>
    (\<forall>r\<in>{0..1}. channel (A r) \<and> unital (A r) \<and> (\<forall>k. \<exists>x y. A r k = outer x y) \<and> entanglement_breaking_rank (kraus_map (A r)) \<le> CARD('d) * CARD('d)) \<and>
    (\<forall>X. kraus_map (A 0) X = (1 / real CARD('d)) *\<^sub>R depolarizing_map 0 X) \<and>
    (\<forall>X. kraus_map (A 1) X = (1 / (real CARD('d) + 1)) *\<^sub>R depolarizing_map 1 X)"
proof -
  let ?d = "real CARD('d)"
  have d0: "0 < ?d" by simp
  define c where "c = 1 / sqrt ?d"
  have cc: "c * c = 1 / ?d" unfolding c_def using d0 by (simp add: real_sqrt_mult[symmetric])
  have n1: "norm (s k) = 1" for k using S unfolding sic_def by (intro norm_one) blast
  have "(\<Sum>k\<in>UNIV. outer (c *\<^sub>R s k) (c *\<^sub>R s k)) = mat 1"
    unfolding outer_scaleR scaleR_scaleR cc scaleR_sum_right[symmetric] sic_tight[OF S]
    by (simp add: vec_eq_iff mat_def scaleR_conv_of_real[where 'a = complex])
  from tight_family_path[OF this] obtain w b where b: "cnj b * b = 1" and w: "\<And>k. w 0 k = (if fst k = snd k then axis (fst k) 1 else 0)"
    "\<And>k. w 1 k = b *s (c *\<^sub>R s k)" "\<And>r. (\<Sum>k\<in>UNIV. outer (w r k) (w r k)) = mat 1" "\<And>k. continuous_on UNIV (\<lambda>r :: real. w r k)" by blast
  define p where "p r k = (if fst k = snd k then 2 * r else 0) + (1 - 2 * r) / ?d" for r and k :: "'d \<times> 'd"
  define F where "F r k = outer (sqrt (p r k) *\<^sub>R axis (fst k) 1) (axis (snd k) 1 :: complex ^ 'd)" for r k
  define G where "G r k = scaled_projection (w (2 * r - 1) k)" for r k
  define A where "A r k = (if r \<le> 1 / 2 then F r k else G r k)" for r k
  have join: "F (1 / 2) k = G (1 / 2) k" for k
  proof (cases "fst k = snd k")
    case True
    have "cinner (axis (snd k) 1) (axis (snd k) 1 :: complex ^ 'd) = 1" unfolding axis_entry(1) by (simp add: axis_def)
    hence "norm (axis (snd k) 1 :: complex ^ 'd) = 1" by (rule norm_one)
    thus ?thesis using True by (simp add: F_def G_def p_def w(1) scaled_projection_def)
  next
    case False
    thus ?thesis by (simp add: F_def G_def p_def w(1) scaled_projection_def outer_def vec_eq_iff)
  qed
  have cont: "continuous_on {0..1} (\<lambda>r. A r k)" for k
    unfolding A_def
  proof (rule continuous_on_cases_le)
    show "continuous_on {t \<in> {0..1}. t \<le> 1 / 2} (\<lambda>r. F r k)"
    proof -
      have "continuous_on {t \<in> {0..1}. t \<le> 1 / 2} (\<lambda>r. p r k)"
        unfolding p_def by (cases "fst k = snd k") (simp_all only: if_True if_False, (intro continuous_intros; simp)+)
      thus ?thesis unfolding F_def outer_scaleR by (intro continuous_on_scaleR continuous_on_real_sqrt continuous_on_const)
    qed
    have "continuous_on UNIV (\<lambda>r. G r k)" unfolding G_def
      by (rule continuous_on_compose2[OF scaled_projection_continuous continuous_on_compose2[OF w(4)]]) (auto intro!: continuous_intros)
    thus "continuous_on {t \<in> {0..1}. 1 / 2 \<le> t} (\<lambda>r. G r k)" by (rule continuous_on_subset) simp
  next
    fix r :: real assume "r = 1 / 2"
    thus "F r k = G r k" using join[of k] by (simp only:)
  qed (rule continuous_on_id)
  have ch: "channel (A r)" and un: "unital (A r)" if r: "r \<in> {0..1}" for r
  proof -
    have "channel (A r) \<and> unital (A r)"
    proof (cases "r \<le> 1 / 2")
      case True
      have "0 \<le> p r k" for k using r True by (simp add: p_def)
      moreover have "(\<Sum>j\<in>UNIV. p r (i, j)) = 1" "(\<Sum>j\<in>UNIV. p r (j, i)) = 1" for i using d0 by (simp_all add: p_def sum.distrib)
      ultimately have "channel (F r)" "unital (F r)" unfolding F_def by (intro classical_part; blast)+
      moreover have "A r = F r" using True by (simp add: A_def fun_eq_iff)
      ultimately show ?thesis by simp
    next
      case False
      hence "A r = G r" by (simp add: A_def fun_eq_iff)
      thus ?thesis unfolding channel_def unital_def kraus_map_def matrix_mul_rid G_def scaled_projection_square by (simp add: w(3) G_def scaled_projection_square)
    qed
    thus "channel (A r)" "unital (A r)" by blast+
  qed
  have start: "kraus_map (A 0) X = (1 / ?d) *\<^sub>R depolarizing_map 0 X" for X
  proof -
    have "A 0 = (\<lambda>k. outer (c *\<^sub>R axis (fst k) 1) (axis (snd k) 1))" by (simp add: A_def F_def p_def c_def real_sqrt_divide fun_eq_iff)
    moreover have "kraus_map (\<lambda>k. outer (c *\<^sub>R axis (fst k) 1) (axis (snd k) 1)) X = (1 / ?d) *\<^sub>R depolarizing_map 0 X"
    proof (rule kraus_map_of_sums)
      fix i j k l :: 'd
      have "(\<Sum>m\<in>UNIV. (c *\<^sub>R axis (fst m) 1 :: complex ^ 'd) $ i * cnj ((c *\<^sub>R axis (fst m) 1 :: complex ^ 'd) $ k) * (axis (snd m) 1 $ j * cnj (axis (snd m) 1 $ l)))
          = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if b = j then (if a = i then (if i = k \<and> j = l then of_real (c * c) else 0) else 0) else 0)"
        unfolding sum_pair by (intro sum.cong refl) (simp add: axis_def scaleR_conv_of_real[where 'a = complex])
      also have "\<dots> = (if i = k \<and> j = l then of_real (c * c) else 0)" by simp
      finally show "(\<Sum>m\<in>UNIV. (c *\<^sub>R axis (fst m) 1 :: complex ^ 'd) $ i * cnj ((c *\<^sub>R axis (fst m) 1 :: complex ^ 'd) $ k) * (axis (snd m) 1 $ j * cnj (axis (snd m) 1 $ l)))
          = of_real (1 / ?d) * ((if i = k \<and> j = l then 1 else 0) + of_real 0 * (if i = l \<and> j = k then 1 else 0))" unfolding cc by simp
    qed
    ultimately show ?thesis by (simp only:)
  qed
  have A1: "A 1 = (\<lambda>k. outer (c *\<^sub>R s k) (s k))"
  proof
    fix k
    have "A 1 k = scaled_projection (c *\<^sub>R s k)" by (simp add: A_def G_def w(2) scaled_projection_phase[OF b])
    also have "\<dots> = outer (c *\<^sub>R s k) (s k)" using d0 by (simp add: scaled_projection_def outer_scaleR n1 c_def)
    finally show "A 1 k = outer (c *\<^sub>R s k) (s k)" .
  qed
  have final: "kraus_map (A 1) X = (1 / (?d + 1)) *\<^sub>R depolarizing_map 1 X" for X
    unfolding A1
  proof (rule kraus_map_of_sums)
    fix i j k l :: 'd
    define Z where "Z = (\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ j * cnj (s m $ l)))"
    define e where "e = (if i = k \<and> j = l then 1 else 0) + (if i = l \<and> j = k then 1 else 0 :: complex)"
    have "(\<Sum>m\<in>UNIV. (c *\<^sub>R s m) $ i * cnj ((c *\<^sub>R s m) $ k) * (s m $ j * cnj (s m $ l))) = of_real (c * c) * Z"
      unfolding Z_def sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[where 'a = complex] mult_ac)
    also have "\<dots> = of_real (1 / (?d + 1)) * e"
    proof -
      have "of_real (?d + 1) * Z = of_real ?d * e" using sic_identity[OF S, of i k j l] unfolding Z_def e_def by (simp add: scaleR_conv_of_real)
      moreover have "of_real (?d + 1) \<noteq> (0 :: complex)" "of_real ?d \<noteq> (0 :: complex)" using d0 unfolding of_real_eq_0_iff by linarith+
      ultimately show ?thesis unfolding cc of_real_divide of_real_1 by (simp add: divide_simps mult.commute del: of_real_add of_real_of_nat_eq)
    qed
    finally show "(\<Sum>m\<in>UNIV. (c *\<^sub>R s m) $ i * cnj ((c *\<^sub>R s m) $ k) * (s m $ j * cnj (s m $ l)))
        = of_real (1 / (?d + 1)) * ((if i = k \<and> j = l then 1 else 0) + of_real 1 * (if i = l \<and> j = k then 1 else 0))"
      unfolding e_def by simp
  qed
  have one: "\<exists>x y. A r k = outer x y" for r k unfolding A_def F_def G_def scaled_projection_def by (cases "r \<le> 1 / 2") auto
  show ?thesis by (rule exI[of _ A]) (intro conjI allI ballI cont ch un one rank_of_family start final; assumption)
qed

end

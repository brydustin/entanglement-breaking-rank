theory Classical_Channels
  imports Finite_Test Common_Outputs
begin

section \<open>Classical channels\<close>

text \<open>A stochastic matrix $p(y|x)$ has the Kraus operators $\sqrt{p(y|x)}\,e_ye_x^*$.\<close>

definition stochastic :: "('d::finite \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> bool" where
  "stochastic p \<longleftrightarrow> (\<forall>x y. p x y \<ge> 0) \<and> (\<forall>x. (\<Sum>y\<in>UNIV. p x y) = 1)"

definition classical_kraus :: "('d::finite \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "classical_kraus p i = mscale (of_real (sqrt (p (fst i) (snd i)))) (unit_matrix (snd i, fst i))"

lemma unit_mult: "unit_matrix (a, b) ** unit_matrix (c, d) = (if b = c then unit_matrix (a, d) else 0)"
  for a b c d :: "'d::finite"
proof -
  have "(unit_matrix (a, b) ** unit_matrix (c, d)) $ i $ j = (\<Sum>k\<in>UNIV. if k = b then (if b = c \<and> i = a \<and> j = d then 1 else 0) else 0)" for i j
    unfolding matrix_matrix_mult_def vec_lambda_beta by (rule sum.cong) auto
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma adj_unit: "adj (unit_matrix (a, b)) = unit_matrix (b, a)"
  by (simp add: adj_def vec_eq_iff)

lemma mat_1_units: "(mat 1 :: complex ^ 'd::finite ^ 'd) = (\<Sum>x\<in>UNIV. unit_matrix (x, x))"
proof -
  have "(\<Sum>x\<in>UNIV. unit_matrix (x, x) $ i $ j) = (\<Sum>x\<in>UNIV. if x = i then (if i = j then 1 else 0) else (0::complex))" for i j :: 'd
    by (rule sum.cong) auto
  thus ?thesis by (simp add: vec_eq_iff sum_matrix_entry mat_def)
qed

lemma classical_sandwich:
  "adj (classical_kraus p (x, u)) ** unit_matrix (v, w) ** classical_kraus p (y, z)
    = (if u = v \<and> w = z then mscale (of_real (sqrt (p x u) * sqrt (p y z))) (unit_matrix (x, y)) else 0)"
  by (simp add: classical_kraus_def mult_mscale adj_unit unit_mult vec_eq_iff mult_ac)

lemma classical_channel:
  assumes p: "stochastic p"
  shows "channel (classical_kraus p)"
proof -
  have "adj (classical_kraus p (x, y)) ** classical_kraus p (x, y) = mscale (of_real (p x y)) (unit_matrix (x, x))" for x y
  proof -
    have "complex_of_real (sqrt (p x y)) * of_real (sqrt (p x y)) = of_real (p x y)"
      using p unfolding of_real_mult[symmetric] by (simp add: stochastic_def)
    thus ?thesis by (simp add: classical_kraus_def mult_mscale adj_unit unit_mult vec_eq_iff flip: mult.assoc)
  qed
  hence "(\<Sum>i\<in>UNIV. adj (classical_kraus p i) ** classical_kraus p i) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. mscale (of_real (p x y)) (unit_matrix (x, x)))"
    unfolding sum.cartesian_product UNIV_Times_UNIV by (intro sum.cong refl) (simp add: case_prod_unfold split_paired_all)
  also have "\<dots> = (\<Sum>x\<in>UNIV. unit_matrix (x, x))"
  proof (rule sum.cong[OF refl])
    fix x
    have "(\<Sum>y\<in>UNIV. complex_of_real (p x y)) = 1" using p unfolding of_real_sum[symmetric] by (simp add: stochastic_def)
    thus "(\<Sum>y\<in>UNIV. mscale (of_real (p x y)) (unit_matrix (x, x))) = unit_matrix (x, x)"
      by (simp add: vec_eq_iff sum_matrix_entry flip: sum_distrib_right)
  qed
  also have "\<dots> = mat 1" by (rule mat_1_units[symmetric])
  finally show ?thesis unfolding channel_def .
qed

definition support :: "('d \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> bool" where
  "support p x y \<longleftrightarrow> p x y > 0"

lemma support_total: "stochastic p \<Longrightarrow> \<exists>y. support p x y"
proof (rule ccontr)
  assume p: "stochastic p" and "\<not> (\<exists>y. support p x y)"
  hence "p x y = 0" for y unfolding support_def stochastic_def by (metis less_eq_real_def)
  hence "(\<Sum>y\<in>UNIV. p x y) = 0" by simp
  thus False using p by (simp add: stochastic_def)
qed

lemma span_units_eq_iff:
  "mspace.span {unit_matrix (x, y) |x y. C x y} = mspace.span {unit_matrix (x, y) |x y. D x y} \<longleftrightarrow> C = D" for C D :: "'d::finite \<Rightarrow> 'd \<Rightarrow> bool"
proof
  have entry: "X $ x $ y = 0" if "X \<in> mspace.span {unit_matrix (x, y) |x y. C x y}" "\<not> C x y" for X and C :: "'d \<Rightarrow> 'd \<Rightarrow> bool" and x y
    using that(1)
  proof (induction rule: mspace.span_induct_alt)
    case (step c X Y)
    thus ?case using that(2) by (auto split: if_splits)
  qed simp
  have le: "C x y \<Longrightarrow> D x y" if "mspace.span {unit_matrix (x, y) |x y. C x y} = mspace.span {unit_matrix (x, y) |x y. D x y}" for C D :: "'d \<Rightarrow> 'd \<Rightarrow> bool" and x y
  proof (rule ccontr)
    assume "C x y" "\<not> D x y"
    hence "unit_matrix (x, y) \<in> mspace.span {unit_matrix (x, y) |x y. D x y}" unfolding that[symmetric] by (intro mspace.span_base) blast
    from entry[OF this \<open>\<not> D x y\<close>] show False by simp
  qed
  assume "mspace.span {unit_matrix (x, y) |x y. C x y} = mspace.span {unit_matrix (x, y) |x y. D x y}"
  from le[OF this] le[OF this[symmetric]] show "C = D" by blast
qed simp

lemma classical_power_system:
  fixes p :: "'d::finite \<Rightarrow> 'd \<Rightarrow> real"
  assumes p: "stochastic p" and "1 \<le> k"
  shows "power_system (classical_kraus p) k = mspace.span {unit_matrix (x, y) |x y. common_output (support p) k x y}"
proof -
  have nz: "p x y = 0 \<or> support p x y" for x y using p unfolding support_def stochastic_def by (metis less_eq_real_def)
  have next_system: "mspace.span {adj (classical_kraus p i) ** X ** classical_kraus p j |i j X. X \<in> mspace.span {unit_matrix (x, y) |x y. C x y}}
      = mspace.span {unit_matrix (x, y) |x y. \<exists>u v. support p x u \<and> support p y v \<and> C u v}" (is "mspace.span ?G = mspace.span ?H") for C
  proof
    have "adj (classical_kraus p i) ** X ** classical_kraus p j \<in> mspace.span ?H" if X: "X \<in> mspace.span {unit_matrix (x, y) |x y. C x y}" for i j X
    proof (rule sandwich_in_span[OF X])
      fix Z assume "Z \<in> {unit_matrix (x, y) |x y. C x y}"
      then obtain v w where Z: "Z = unit_matrix (v, w)" "C v w" by blast
      obtain x u y z where i: "i = (x, u)" and j: "j = (y, z)" by (metis surj_pair)
      show "adj (classical_kraus p i) ** Z ** classical_kraus p j \<in> mspace.span ?H"
      proof (cases "u = v \<and> w = z \<and> support p x u \<and> support p y z")
        case True
        hence "unit_matrix (x, y) \<in> ?H" using Z(2) by blast
        thus ?thesis unfolding Z i j classical_sandwich using True by (simp add: mspace.span_scale mspace.span_base)
      next
        case False
        hence "u = v \<and> w = z \<Longrightarrow> sqrt (p x u) * sqrt (p y z) = 0" using nz[of x u] nz[of y z] by auto
        hence "adj (classical_kraus p i) ** Z ** classical_kraus p j = 0" unfolding Z i j classical_sandwich by (simp add: vec_eq_iff)
        thus ?thesis by (simp add: mspace.span_zero)
      qed
    qed
    thus "mspace.span ?G \<subseteq> mspace.span ?H" by (intro mspace.span_minimal mspace.subspace_span) blast
    have "unit_matrix (x, y) \<in> mspace.span ?G" if h: "support p x u" "support p y v" "C u v" for x y u v
    proof -
      let ?c = "complex_of_real (sqrt (p x u) * sqrt (p y v))"
      have c: "?c \<noteq> 0" using h(1,2) by (simp add: support_def)
      have "adj (classical_kraus p (x, u)) ** unit_matrix (u, v) ** classical_kraus p (y, v) \<in> mspace.span ?G"
        using h(3) by (intro mspace.span_base) (blast intro: mspace.span_base)
      hence "mscale ?c (unit_matrix (x, y)) \<in> mspace.span ?G" unfolding classical_sandwich by (simp only: simp_thms if_True)
      hence "mscale (1 / ?c) (mscale ?c (unit_matrix (x, y))) \<in> mspace.span ?G" by (rule mspace.span_scale)
      moreover have "mscale (1 / ?c) (mscale ?c (unit_matrix (x, y))) = unit_matrix (x, y)" using c by (simp add: vec_eq_iff)
      ultimately show ?thesis by simp
    qed
    thus "mspace.span ?H \<subseteq> mspace.span ?G" by (intro mspace.span_minimal mspace.subspace_span) blast
  qed
  have one: "(mat 1 :: complex ^ 'd ^ 'd) \<in> mspace.span {unit_matrix (x, y) |x y. x = y}"
  proof -
    have "(mat 1 :: complex ^ 'd ^ 'd) = (\<Sum>x\<in>UNIV. unit_matrix (x, x))" by (rule mat_1_units)
    thus ?thesis by (simp only:) (rule mspace.span_sum, rule mspace.span_base, blast)
  qed
  have first: "power_system (classical_kraus p) (Suc 0)
      = mspace.span {adj (classical_kraus p i) ** X ** classical_kraus p j |i j X. X \<in> mspace.span {unit_matrix (x, y) |x y. x = y}}" (is "?L = mspace.span ?G")
  proof
    have "mspace.span {mat 1} \<subseteq> mspace.span {unit_matrix (x, y) |x y. (x :: 'd) = y}" using one by (intro mspace.span_minimal mspace.subspace_span) simp
    thus "?L \<subseteq> mspace.span ?G" unfolding power_system.simps by (intro mspace.span_mono) blast
    have "adj (classical_kraus p i) ** X ** classical_kraus p j \<in> ?L" if X: "X \<in> mspace.span {unit_matrix (x, y) |x y. x = y}" for i j X
      unfolding power_system.simps
    proof (rule sandwich_in_span[OF X])
      fix Z :: "complex ^ 'd ^ 'd" assume "Z \<in> {unit_matrix (x, y) |x y. x = y}"
      then obtain v where Z: "Z = unit_matrix (v, v)" by blast
      obtain x u y z where i: "i = (x, u)" and j: "j = (y, z)" by (metis surj_pair)
      let ?K = "{adj (classical_kraus p i) ** X ** classical_kraus p j |i j X. X \<in> mspace.span {mat 1}}"
      show "adj (classical_kraus p i) ** Z ** classical_kraus p j \<in> mspace.span ?K"
      proof (cases "u = v \<and> v = z")
        case True
        have "adj (classical_kraus p i) ** Z ** classical_kraus p j = adj (classical_kraus p i) ** mat 1 ** classical_kraus p j"
          unfolding Z i j classical_sandwich using True by (simp add: classical_kraus_def mult_mscale adj_unit unit_mult vec_eq_iff mult_ac)
        moreover have "adj (classical_kraus p i) ** mat 1 ** classical_kraus p j \<in> ?K" using mspace.span_base[of "mat 1" "{mat 1}"] by blast
        ultimately show ?thesis by (simp only: mspace.span_base)
      next
        case False
        hence "adj (classical_kraus p i) ** Z ** classical_kraus p j = 0" unfolding Z i j classical_sandwich by auto
        thus ?thesis by (simp add: mspace.span_zero)
      qed
    qed
    thus "mspace.span ?G \<subseteq> ?L" by (intro mspace.span_minimal subspace_power_system) blast
  qed
  show ?thesis using \<open>1 \<le> k\<close>
  proof (induction k rule: dec_induct)
    case base
    show ?case unfolding One_nat_def first next_system common_output_Suc common_output_0 ..
  next
    case (step n)
    show ?case unfolding power_system.simps(2) step.IH next_system common_output_Suc ..
  qed
qed

corollary classical_systems_eq_iff:
  assumes "stochastic p" "stochastic q" "1 \<le> k"
  shows "power_system (classical_kraus p) k = power_system (classical_kraus q) k \<longleftrightarrow> common_output (support p) k = common_output (support q) k"
  unfolding classical_power_system[OF assms(1,3)] classical_power_system[OF assms(2,3)] by (rule span_units_eq_iff)

text \<open>Every relation without dead ends is the support of a stochastic matrix.\<close>

lemma stochastic_with_support:
  fixes E :: "'d::finite \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "\<And>x. \<exists>y. E x y"
  shows "\<exists>p. stochastic p \<and> support p = E"
proof -
  define p where "p x y = (if E x y then 1 / real (card {y. E x y}) else 0)" for x y
  have c: "card {y. E x y} > 0" for x using assms[of x] by (simp add: card_gt_0_iff)
  have "(\<Sum>y\<in>UNIV. p x y) = 1" for x
  proof -
    have "(\<Sum>y\<in>UNIV. p x y) = (\<Sum>y\<in>{y. E x y}. 1 / real (card {y. E x y}))" unfolding p_def by (simp add: sum.If_cases)
    thus ?thesis using c[of x] assms[of x] by simp
  qed
  hence "stochastic p" by (simp add: stochastic_def p_def)
  moreover have "support p = E"
  proof (intro ext)
    fix x y show "support p x y = E x y" using c[of x] by (cases "E x y") (simp_all add: support_def p_def)
  qed
  ultimately show ?thesis by blast
qed

end

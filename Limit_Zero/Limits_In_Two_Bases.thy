theory Limits_In_Two_Bases
  imports Equal_Distances
begin

section \<open>No limit has both factors in orthonormal bases\<close>

lemma product_limit_swap:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>"
  shows "product_limit t (\<lambda>n (j, i). y n (i, j)) (\<lambda>n (j, i). x n (i, j)) f e (\<lambda>j i. \<theta> i j) (\<lambda>j i. \<phi> i j)"
proof -
  have "normal_decomposition (t n) (\<lambda>(j, i). y n (i, j)) (\<lambda>(j, i). x n (i, j))" for n
  proof -
    note N = product_limitD(1)[OF P, of n]
    note ND = normal_decompositionD[OF N]
    have 1: "cinner (x n k) (y n k) = of_real (nu CARD('d) (t n))" for k by (subst cinner_commute) (simp add: ND(3))
    have 2: "cinner (y n j) (y n k) * cinner (x n k) (x n j) = of_real (tau CARD('d) (t n))" if "j \<noteq> k" for j k
      using ND(4)[OF that[symmetric]] by (simp add: mult.commute)
    have 3: "of_real (real CARD('d) + t n) * (\<Sum>m\<in>UNIV. y n m $ a * cnj (y n m $ c) * (x n m $ b * cnj (x n m $ e)))
        = of_real CARD('d) * ((if a = c \<and> b = e then 1 else 0) + of_real (t n) * (if a = e \<and> b = c then 1 else 0))" for a b c e
      using ND(5)[of b e a c] by (simp add: mult_ac conj_commute eq_commute)
    have s: "(\<Sum>m\<in>UNIV. h (prod.swap m)) = (\<Sum>m\<in>UNIV. h m)" for h :: "'d \<times> 'd \<Rightarrow> complex"
      by (rule sum.reindex_bij_witness[of _ prod.swap prod.swap]) auto
    have f: "(\<lambda>(j, i). y n (i, j)) = (\<lambda>m. y n (prod.swap m))" "(\<lambda>(j, i). x n (i, j)) = (\<lambda>m. x n (prod.swap m))" by auto
    show ?thesis unfolding normal_decomposition_def f
      using ND(1,2) 1 2 3 s[of "\<lambda>m. y n m $ _ * cnj (y n m $ _) * (x n m $ _ * cnj (x n m $ _))"]
      by (auto simp: inj_eq[OF inj_swap])
  qed
  thus ?thesis using P unfolding product_limit_def by simp
qed

lemma product_limit_subsequence:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes "product_limit t x y e f \<phi> \<theta>" "strict_mono r"
  shows "product_limit (\<lambda>n. t (r n)) (\<lambda>n. x (r n)) (\<lambda>n. y (r n)) e f \<phi> \<theta>"
proof -
  note D = product_limitD[OF assms(1)] and S = subsequence_limit[OF _ assms(2)]
  show ?thesis unfolding product_limit_def using D(1-4,6-9) S[OF D(5)] S[OF D(10)] S[OF D(11)] by blast
qed

lemma tau_nonzero:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>" and d: "2 \<le> CARD('d)"
  shows "tau CARD('d) (t n) \<noteq> 0"
proof -
  have "0 < real CARD('d) + t n" by (rule parameter_bounds(1)[OF product_limitD(3,4)[OF P]]) (use d in simp)
  thus ?thesis unfolding tau_def using product_limitD(2)[OF P, of n] by simp
qed

lemma unit_phase: "cmod c = 1 \<Longrightarrow> cnj c * c = 1" "cmod c = 1 \<Longrightarrow> c * cnj c = 1"
  using complex_norm_square[of c] by (simp_all add: mult.commute)

lemma product_limit_overlaps:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>"
  shows "cinner (e i) (f j) = of_real (1 / sqrt CARD('d)) * cnj (cnj (\<phi> i j) * \<theta> i j)"
proof -
  note D = product_limitD[OF P]
  have "(\<lambda>n. cinner (y n (i, j)) (x n (i, j))) \<longlonglongrightarrow> cinner (\<theta> i j *s f j) (\<phi> i j *s e i)" by (rule tendsto_cinner[OF D(11,10)])
  moreover have "(\<lambda>n. cinner (y n (i, j)) (x n (i, j))) \<longlonglongrightarrow> of_real (1 / sqrt CARD('d))"
    unfolding normal_decompositionD(3)[OF D(1)] by (intro tendsto_of_real nu_tendsto D(5)) simp
  ultimately have "cinner (\<theta> i j *s f j) (\<phi> i j *s e i) = of_real (1 / sqrt CARD('d))" by (rule LIMSEQ_unique)
  hence "cnj (cnj (\<theta> i j) * \<phi> i j * cinner (f j) (e i)) = of_real (1 / sqrt CARD('d))" by (simp add: cinner_scale_left cinner_scale_right mult_ac)
  hence "\<theta> i j * cnj (\<phi> i j) * cinner (e i) (f j) = of_real (1 / sqrt CARD('d))" by (simp add: cinner_commute[of "e i" "f j"])
  hence "cnj (\<theta> i j * cnj (\<phi> i j)) * (\<theta> i j * cnj (\<phi> i j) * cinner (e i) (f j)) = cnj (\<theta> i j * cnj (\<phi> i j)) * of_real (1 / sqrt CARD('d))" by simp
  moreover have "cnj (\<theta> i j * cnj (\<phi> i j)) * (\<theta> i j * cnj (\<phi> i j)) = 1" by (rule unit_phase) (simp add: norm_mult D)
  ultimately have "cinner (e i) (f j) = cnj (\<theta> i j * cnj (\<phi> i j)) * of_real (1 / sqrt CARD('d))" by (metis mult.assoc mult_1_left)
  thus ?thesis by (simp add: mult_ac)
qed

definition phase_column :: "('d \<Rightarrow> 'd \<Rightarrow> complex) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex" where
  "phase_column \<psi> i p j = cnj (\<psi> p j) * \<psi> i j"

lemma phase_column_facts:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes g: "\<And>i j. cinner (e i) (f j) = of_real (1 / sqrt CARD('d)) * cnj (\<psi> i j)" and u: "\<And>i j. cmod (\<psi> i j) = 1"
    and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and f: "\<And>j l. cinner (f j) (f l) = (if j = l then 1 else 0)"
  shows "cmod (phase_column \<psi> i p j) = 1" "i \<noteq> p \<Longrightarrow> (\<Sum>j\<in>UNIV. phase_column \<psi> i p j) = 0"
    "minor_of_overlaps e f i p j l = cmod (phase_column \<psi> i p j - phase_column \<psi> i p l)"
proof -
  let ?k = "complex_of_real (1 / sqrt CARD('d))"
  have k: "?k * ?k * of_nat CARD('d) = 1"
  proof -
    have "1 / sqrt (real CARD('d)) * (1 / sqrt (real CARD('d))) * real CARD('d) = 1" by simp
    from arg_cong[OF this, of complex_of_real] show ?thesis by (simp only: of_real_mult of_real_of_nat_eq of_real_1)
  qed
  show "cmod (phase_column \<psi> i p j) = 1" unfolding phase_column_def by (simp add: norm_mult u)
  show "(\<Sum>j\<in>UNIV. phase_column \<psi> i p j) = 0" if "i \<noteq> p"
  proof -
    have "cinner (e p) (f j) * cinner (f j) (e i) = ?k * ?k * phase_column \<psi> i p j" for j
      unfolding cinner_commute[of "f j" "e i"] g phase_column_def by simp
    hence "?k * ?k * (\<Sum>j\<in>UNIV. phase_column \<psi> i p j) = (\<Sum>j\<in>UNIV. cinner (e p) (f j) * cinner (f j) (e i))" unfolding sum_distrib_left by simp
    also have "\<dots> = 0" unfolding parseval[OF f] e using that by simp
    finally show ?thesis by simp
  qed
  have m: "real CARD('d) * cmod (?k * ?k * z) = cmod z" for z
  proof -
    have "real CARD('d) * cmod (?k * ?k * z) = cmod (of_nat CARD('d) * (?k * ?k * z))" by (simp only: norm_mult norm_of_nat)
    also have "of_nat CARD('d) * (?k * ?k * z) = (?k * ?k * of_nat CARD('d)) * z" by (simp only: mult_ac)
    finally show ?thesis unfolding k by simp
  qed
  have "minor_of_overlaps e f i p j l = real CARD('d) * cmod (?k * ?k * (cnj (\<psi> i j) * cnj (\<psi> p l) - cnj (\<psi> i l) * cnj (\<psi> p j)))"
    unfolding minor_of_overlaps_def g by (simp only: right_diff_distrib mult_ac)
  also have "\<dots> = cmod (cnj (\<psi> i j * \<psi> p l - \<psi> i l * \<psi> p j))" unfolding m by simp
  also have "\<dots> = cmod (\<psi> i j * \<psi> p l - \<psi> i l * \<psi> p j)" by (rule complex_mod_cnj)
  also have "\<psi> i j * \<psi> p l - \<psi> i l * \<psi> p j = \<psi> p j * \<psi> p l * (phase_column \<psi> i p j - phase_column \<psi> i p l)"
  proof -
    have "\<psi> p j * \<psi> p l * (phase_column \<psi> i p j - phase_column \<psi> i p l) = (\<psi> p j * cnj (\<psi> p j)) * \<psi> i j * \<psi> p l - (\<psi> p l * cnj (\<psi> p l)) * \<psi> i l * \<psi> p j"
      unfolding phase_column_def by (simp only: right_diff_distrib mult_ac)
    thus ?thesis unfolding unit_phase(2)[OF u] by simp
  qed
  also have "cmod \<dots> = cmod (phase_column \<psi> i p j - phase_column \<psi> i p l)" by (simp add: norm_mult u)
  finally show "minor_of_overlaps e f i p j l = cmod (phase_column \<psi> i p j - phase_column \<psi> i p l)" .
qed

lemma minor_swap: "minor_of_overlaps f e j l i p = minor_of_overlaps e f i p j l"
proof -
  have "cinner (f j) (e i) * cinner (f l) (e p) - cinner (f j) (e p) * cinner (f l) (e i) = cnj (cinner (e i) (f j) * cinner (e p) (f l) - cinner (e i) (f l) * cinner (e p) (f j))"
    unfolding cinner_commute[of "f _" "e _"] by simp
  thus ?thesis unfolding minor_of_overlaps_def by (simp only: complex_mod_cnj)
qed

lemma distance_table_of_limit:
  fixes e f :: "'d::finite \<Rightarrow> complex ^ 'd"
  assumes P: "product_limit t x y e f \<phi> \<theta>"
  shows "distance_table (minor_of_overlaps e f)"
proof -
  have half: "\<exists>w :: 'd \<Rightarrow> complex. (\<forall>j. cmod (w j) = 1) \<and> (\<Sum>j\<in>UNIV. w j) = 0 \<and> (\<forall>j l. minor_of_overlaps e f i p j l = cmod (w j - w l))"
    if P: "product_limit t x y e f \<phi> \<theta>" and ip: "i \<noteq> p" for t x y \<phi> \<theta> i p and e f :: "'d \<Rightarrow> complex ^ 'd"
  proof -
    have "cmod (cnj (\<phi> i j) * \<theta> i j) = 1" for i j by (simp add: norm_mult product_limitD[OF P])
    note F = phase_column_facts[of e f "\<lambda>i j. cnj (\<phi> i j) * \<theta> i j", OF product_limit_overlaps[OF P] this product_limitD(6,7)[OF P]]
    show ?thesis using F(1) F(2)[OF ip] F(3) by blast
  qed
  show ?thesis unfolding distance_table_def
    using half[OF P] half[OF product_limit_swap[OF P]] unfolding minor_swap[of f e] by blast
qed

end

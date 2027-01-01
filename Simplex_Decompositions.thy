theory Simplex_Decompositions
  imports Plane_Families Hermitian_Expansion Pauli_Orbits
begin

section \<open>Decompositions as simplices\<close>

text \<open>Let $N_k=x_ky_k^*$.  A decomposition of $\Phi_t$ with $d^2$ terms is a family of $d^2$ rank-one matrices of norm one
with trace $\nu$ and $\langle N_j,N_k\rangle=\tau$ for $j\ne k$.  The matrices $N_k-c_tI$ are then orthogonal.\<close>

definition simplex_shift :: "real \<Rightarrow> real \<Rightarrow> real" where
  "simplex_shift D t = (nu D t - 1 / sqrt (D + t)) / D"

lemma simplex_shift_root:
  assumes D: "D > 0" and dt: "D + t > 0" and tl: "- 1 \<le> t * D"
  shows "D * (simplex_shift D t)\<^sup>2 - 2 * nu D t * simplex_shift D t + tau D t = 0"
    and "nu D t - D * simplex_shift D t = 1 / sqrt (D + t)"
proof -
  define e where "e = 1 / sqrt (D + t)"
  have e: "e\<^sup>2 = 1 / (D + t)" using dt by (simp add: e_def power_divide)
  have nu: "(nu D t)\<^sup>2 = (1 + t * D) / (D + t)" unfolding nu_def using dt tl by simp
  show s: "nu D t - D * simplex_shift D t = 1 / sqrt (D + t)" using D by (simp add: simplex_shift_def)
  have "D * (D * (simplex_shift D t)\<^sup>2 - 2 * nu D t * simplex_shift D t + tau D t) = e\<^sup>2 - (nu D t)\<^sup>2 + D * tau D t"
    unfolding s[folded e_def, symmetric] by (simp add: power2_eq_square algebra_simps)
  also have "\<dots> = 0" unfolding e nu tau_def using dt by (simp add: field_simps)
  finally show "D * (simplex_shift D t)\<^sup>2 - 2 * nu D t * simplex_shift D t + tau D t = 0" using D by simp
qed

lemma trace_outer: "trace (outer x y) = cinner y x"
  by (simp add: trace_def outer_def cinner_def mult.commute)

lemma hs_shift: "hs (A - mat a) (B - mat b) = hs A B - b * cnj (trace A) - cnj a * trace B + of_nat CARD('d) * (cnj a * b)"
  for A B :: "complex ^ 'd::finite ^ 'd"
proof -
  have "cnj ((A - mat a) $ i $ j) * (B - mat b) $ i $ j
      = cnj (A $ i $ j) * B $ i $ j - (if i = j then b * cnj (A $ i $ j) else 0) - (if i = j then cnj a * B $ i $ j else 0) + (if i = j then cnj a * b else 0)" for i j
    by (simp add: mat_def algebra_simps)
  thus ?thesis unfolding hs_def by (simp add: sum.distrib sum_subtractf trace_def sum_distrib_left)
qed

lemma orthogonal_family_complete:
  fixes M :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "\<And>j k. hs (M j) (M k) = (if j = k then r else 0)" and "r \<noteq> 0"
  shows "(\<Sum>m\<in>UNIV. M m $ i $ j * cnj (M m $ k $ l)) = (if i = k \<and> j = l then r else 0)"
proof -
  have "(\<Sum>m\<in>UNIV. cnj (M p $ fst m $ snd m) * M q $ fst m $ snd m) = (if p = q then r else 0)" for p q
    using assms(1)[of p q] unfolding hs_def sum_pair by simp
  from right_inverse_imp_left_inverse[where f = "\<lambda>p m. cnj (M p $ fst m $ snd m)" and g = "\<lambda>m q. M q $ fst m $ snd m", OF this assms(2), of "(i, j)" "(k, l)"]
  show ?thesis by simp
qed

lemma one_minus_tau: "1 - tau D t = D / (D + t)" if "D + t > 0"
  using that by (simp add: tau_def field_simps)

lemma shifted_simplex_orthogonal:
  fixes N :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  defines "D \<equiv> real CARD('d)"
  assumes dt: "D + t > 0" and tl: "- 1 \<le> t * D"
    and tr: "\<And>k. trace (N k) = of_real (nu D t)" and g: "\<And>j k. hs (N j) (N k) = (if j = k then 1 else of_real (tau D t))"
  shows "hs (N j - mat (of_real (simplex_shift D t))) (N k - mat (of_real (simplex_shift D t))) = (if j = k then of_real (D / (D + t)) else 0)"
proof -
  let ?c = "simplex_shift D t"
  have D: "D > 0" by (simp add: D_def)
  have "hs (N j - mat (of_real ?c)) (N k - mat (of_real ?c)) = hs (N j) (N k) + of_real (D * ?c\<^sup>2 - 2 * nu D t * ?c)"
    unfolding hs_shift tr by (simp add: D_def power2_eq_square algebra_simps)
  also have "D * ?c\<^sup>2 - 2 * nu D t * ?c = - tau D t" using simplex_shift_root(1)[OF D dt tl] by linarith
  finally show ?thesis unfolding g one_minus_tau[OF dt, symmetric] by simp
qed

theorem simplex_entries:
  fixes N :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  defines "D \<equiv> real CARD('d)"
  assumes dt: "D + t > 0" and tl: "- 1 \<le> t * D"
    and tr: "\<And>k. trace (N k) = of_real (nu D t)" and g: "\<And>j k. hs (N j) (N k) = (if j = k then 1 else of_real (tau D t))"
  shows "of_real ((D + t) / D) * (\<Sum>m\<in>UNIV. N m $ i $ j * cnj (N m $ k $ l))
      = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
proof -
  define c e w where "c = simplex_shift D t" and "e = 1 / sqrt (D + t)" and "w = (D + t) / D"
  have D: "D > 0" by (simp add: D_def)
  note root = simplex_shift_root[OF D dt tl, folded c_def e_def]
  have e: "e > 0" "e * e * (D + t) = 1" using dt by (simp_all add: e_def)
  have w: "w * (D / (D + t)) = 1" "w * (D * (e * e)) = 1"
  proof -
    show "w * (D / (D + t)) = 1" using D dt by (simp add: w_def)
    have "w * (D * (e * e)) = e * e * (D + t)" using D by (simp add: w_def)
    thus "w * (D * (e * e)) = 1" unfolding e(2) .
  qed
  define M where "M k = N k - mat (of_real c)" for k
  have NM: "N m $ i $ j = M m $ i $ j + (if i = j then of_real c else 0)" for m i j by (simp add: M_def mat_def)
  have o: "hs (M j) (M k) = (if j = k then of_real (D / (D + t)) else 0)" for j k
    unfolding M_def c_def D_def by (rule shifted_simplex_orthogonal) (use dt tl tr g in \<open>simp_all add: D_def\<close>)
  have C: "of_real w * (\<Sum>m\<in>UNIV. M m $ i $ j * cnj (M m $ k $ l)) = (if i = k \<and> j = l then 1 else 0)" for i j k l
  proof -
    have "(\<Sum>m\<in>UNIV. M m $ i $ j * cnj (M m $ k $ l)) = (if i = k \<and> j = l then of_real (D / (D + t)) else 0)"
      by (rule orthogonal_family_complete[OF o], unfold of_real_eq_0_iff) (use D dt in simp)
    thus ?thesis using arg_cong[OF w(1), of complex_of_real] by (simp only: of_real_mult of_real_1 mult_zero_right if_distrib[of "(*) (complex_of_real w)"] cong: if_cong)
  qed
  have trM: "trace (M m) = of_real e" for m
  proof -
    have "trace (M m) = trace (N m) - of_real (D * c)" by (simp add: M_def trace_def mat_def sum_subtractf D_def)
    thus ?thesis unfolding tr of_real_diff[symmetric] root(2) .
  qed
  have SM: "of_real (w * e) * (\<Sum>m\<in>UNIV. M m $ i $ j) = (if i = j then 1 else 0)" for i j
  proof -
    have "of_real (w * e) * (\<Sum>m\<in>UNIV. M m $ i $ j) = of_real w * (\<Sum>m\<in>UNIV. M m $ i $ j * cnj (trace (M m)))"
      unfolding trM by (simp add: sum_distrib_left mult_ac)
    also have "\<dots> = (\<Sum>k\<in>UNIV. of_real w * (\<Sum>m\<in>UNIV. M m $ i $ j * cnj (M m $ k $ k)))"
      unfolding trace_def cnj_sum sum_distrib_left by (rule sum.swap)
    also have "\<dots> = (\<Sum>k\<in>UNIV. if i = k then (if j = k then 1 else 0) else 0)" unfolding C by (intro sum.cong refl) simp
    finally show ?thesis by simp
  qed
  have SM': "of_real (w * e) * (\<Sum>m\<in>UNIV. cnj (M m $ i $ j)) = (if i = j then 1 else 0)" for i j
    using arg_cong[OF SM[of i j], of cnj] by (simp split: if_splits)
  have sc: "2 * (c / e) + w * (D * D) * (c * c) = t"
  proof -
    have "e * e * (2 * (c / e) + w * (D * D) * (c * c)) = 2 * c * e + (w * (D * (e * e))) * (D * (c * c))" using e(1) by (simp add: field_simps)
    also have "\<dots> = tau D t" unfolding w(2) using root by algebra
    also have "\<dots> = e * e * t"
    proof -
      have "t = e * e * t * (D + t)" using e(2) by algebra
      thus ?thesis unfolding tau_def using dt by (subst nonzero_divide_eq_eq) simp_all
    qed
    finally show ?thesis using e(1) by simp
  qed
  let ?a = "if i = j then 1 else 0 :: complex" and ?b = "if k = l then 1 else 0 :: complex"
  have "N m $ i $ j * cnj (N m $ k $ l) = M m $ i $ j * cnj (M m $ k $ l) + of_real c * ?b * M m $ i $ j + of_real c * ?a * cnj (M m $ k $ l) + of_real (c * c) * (?a * ?b)" for m
    unfolding NM by (simp add: algebra_simps)
  hence "of_real w * (\<Sum>m\<in>UNIV. N m $ i $ j * cnj (N m $ k $ l))
      = of_real w * (\<Sum>m\<in>UNIV. M m $ i $ j * cnj (M m $ k $ l)) + of_real (c / e) * ?b * (of_real (w * e) * (\<Sum>m\<in>UNIV. M m $ i $ j))
       + of_real (c / e) * ?a * (of_real (w * e) * (\<Sum>m\<in>UNIV. cnj (M m $ k $ l))) + of_real (w * (D * D) * (c * c)) * (?a * ?b)"
  proof -
    have f: "complex_of_real (c / e) * q * (of_real (w * e) * u) = of_real w * (of_real c * q * u)" for q u using e(1) by simp
    have card: "(\<Sum>m\<in>(UNIV :: ('d \<times> 'd) set). q) = of_real (D * D) * q" for q :: complex by (simp add: D_def)
    assume "\<And>m. N m $ i $ j * cnj (N m $ k $ l) = M m $ i $ j * cnj (M m $ k $ l) + of_real c * ?b * M m $ i $ j + of_real c * ?a * cnj (M m $ k $ l) + of_real (c * c) * (?a * ?b)"
    thus ?thesis unfolding f by (simp only: sum.distrib card sum_distrib_left[symmetric] distrib_left) (simp only: of_real_mult mult_ac)
  qed
  also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real (2 * (c / e) + w * (D * D) * (c * c)) * (?a * ?b)"
    unfolding C SM SM' of_real_add by (simp add: algebra_simps)
  finally have "of_real w * (\<Sum>m\<in>UNIV. N m $ i $ j * cnj (N m $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (?a * ?b)" unfolding sc .
  moreover have "?a * ?b = (if i = j \<and> k = l then 1 else 0)" by simp
  ultimately show ?thesis unfolding w_def by (simp only:)
qed

text \<open>The converse direction of the characterisation: a simplex gives a decomposition.\<close>

corollary simplex_gives_decomposition:
  fixes N :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  defines "D \<equiv> real CARD('d)"
  assumes dt: "D + t > 0" and tl: "- 1 \<le> t * D"
    and "\<And>k. trace (N k) = of_real (nu D t)" and "\<And>j k. hs (N j) (N k) = (if j = k then 1 else of_real (tau D t))"
  shows "depolarizing_map t X = (\<Sum>m\<in>UNIV. (sqrt ((D + t) / D) *\<^sub>R N m) ** X ** adj (sqrt ((D + t) / D) *\<^sub>R N m))"
proof (rule depolarizing_from_entries)
  fix i j k l
  let ?r = "sqrt ((D + t) / D)"
  have r: "complex_of_real ?r * of_real ?r = of_real ((D + t) / D)" unfolding of_real_mult[symmetric] using dt by (simp add: D_def)
  have "(\<Sum>m\<in>UNIV. (?r *\<^sub>R N m) $ i $ j * cnj ((?r *\<^sub>R N m) $ k $ l)) = of_real ?r * of_real ?r * (\<Sum>m\<in>UNIV. N m $ i $ j * cnj (N m $ k $ l))"
    unfolding sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)
  also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
    unfolding r unfolding D_def by (rule simplex_entries) (use assms in simp_all)
  finally show "(\<Sum>m\<in>UNIV. (?r *\<^sub>R N m) $ i $ j * cnj ((?r *\<^sub>R N m) $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)" .
qed

lemma normal_decomposition_simplex:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y"
  shows "trace (outer (x k) (y k)) = of_real (nu CARD('d) t)"
    and "hs (outer (x j) (y j)) (outer (x k) (y k)) = (if j = k then 1 else of_real (tau CARD('d) t))"
  using normal_decompositionD[OF N] by (simp_all add: trace_outer hs_outer_outer)

section \<open>The matrix of the products\<close>

text \<open>The matrix $H_{jk}=(d+t)\mathrm{Tr}(N_jN_k)$ is symmetric, its entries off the diagonal have modulus one, and
$(H-tJ)(H-tJ)^*=d^2I$.\<close>

definition product_matrix :: "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> 'd \<times> 'd \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex" where
  "product_matrix t x y j k = of_real (real CARD('d) + t) * trace (outer (x j) (y j) ** outer (x k) (y k))"

lemma trace_mult: "trace (A ** B) = hs (adj A) B" for A B :: "complex ^ 'd::finite ^ 'd"
  unfolding trace_def hs_def matrix_matrix_mult_def adj_def by (simp, rule sum.swap)

lemma trace_outer_outer: "trace (outer a b ** outer c e) = cinner b c * cinner e a" for a b c e :: "complex ^ 'd::finite"
  unfolding trace_mult adj_outer hs_outer_outer by (simp add: mult.commute)

lemma product_matrix_alt: "product_matrix t x y j k = of_real (real CARD('d) + t) * (cinner (y j) (x k) * cinner (y k) (x j))"
  for x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  unfolding product_matrix_def trace_mult adj_outer hs_outer_outer ..

theorem product_matrix_properties:
  fixes t :: real
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  defines "D \<equiv> real CARD('d)" and "H \<equiv> product_matrix t x y"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * D" and d: "CARD('d) \<ge> 2"
  shows "H j k = H k j" and "H k k = of_real (1 + t * D)" and "j \<noteq> k \<Longrightarrow> cmod (H j k) = 1"
    and "(\<Sum>k\<in>UNIV. (H j k - of_real t) * cnj (H l k - of_real t)) = (if j = l then of_real (D\<^sup>2) else 0)"
    and "(\<Sum>k\<in>UNIV. H j k) = of_real (D * (1 + t * D))"
proof -
  have D2: "2 \<le> D" using d by (simp add: D_def)
  have D0: "D > 0" using D2 by simp
  have t2: "t\<^sup>2 \<noteq> 1" and dt: "D + t > 0"
  proof -
    have tm: "- 1 < t"
    proof (rule ccontr)
      assume "\<not> - 1 < t"
      hence "t * D \<le> (- 1) * D" using D2 by (intro mult_right_mono) auto
      thus False using tl D2 by linarith
    qed
    show "D + t > 0" using tm D2 by linarith
    show "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
  qed
  note R = normal_relations[OF N t0 t2 dt[unfolded D_def], folded D_def]
  note ND = normal_decompositionD[OF N, folded D_def]
  have nu2: "(nu D t)\<^sup>2 = (1 + t * D) / (D + t)" unfolding nu_def using dt tl by simp
  have dn: "(D + t) * (nu D t * nu D t) = 1 + t * D" using nu2 dt by (simp add: power2_eq_square)
  show "H j k = H k j" unfolding H_def product_matrix_alt by (simp only: mult_ac)
  show "H k k = of_real (1 + t * D)" unfolding H_def product_matrix_alt ND D_def[symmetric] dn[symmetric] by simp
  show "cmod (H j k) = 1" if jk: "j \<noteq> k"
  proof -
    have "cmod (cinner (y k) (x j)) = cmod (cinner (x j) (y k))" by (subst cinner_commute) simp
    hence "(cmod (cinner (y j) (x k)) * cmod (cinner (y k) (x j)))\<^sup>2 = (1 / (D + t))\<^sup>2"
      using R(2,3)[OF jk] by (simp add: power_mult_distrib) (simp add: power2_eq_square)
    hence "cmod (cinner (y j) (x k)) * cmod (cinner (y k) (x j)) = 1 / (D + t)" using dt by (simp add: power2_eq_iff_nonneg)
    thus ?thesis unfolding H_def product_matrix_alt norm_mult norm_of_real D_def[symmetric] using dt by simp
  qed
  define P M where "P k = outer (x k) (y k)" and "M k = P k - mat (of_real (simplex_shift D t))" for k
  let ?c = "simplex_shift D t"
  have S: "trace (P k) = of_real (nu D t)" "hs (P j) (P k) = (if j = k then 1 else of_real (tau D t))" for j k
    unfolding P_def D_def by (rule normal_decomposition_simplex[OF N])+
  have o: "hs (M j) (M k) = (if j = k then of_real (D / (D + t)) else 0)" for j k
    unfolding M_def D_def by (rule shifted_simplex_orthogonal) (use dt tl S in \<open>simp_all add: D_def\<close>)
  have e: "H j k - of_real t = of_real (D + t) * hs (adj (M j)) (M k)" for j k
  proof -
    have "adj (M j) = adj (P j) - mat (of_real ?c)" by (simp add: M_def adj_def mat_def vec_eq_iff)
    hence "hs (adj (M j)) (M k) = hs (adj (P j)) (P k) - of_real ?c * cnj (trace (adj (P j))) - of_real ?c * trace (P k) + of_nat CARD('d) * (of_real ?c * of_real ?c)"
      unfolding M_def by (simp add: hs_shift)
    also have "trace (adj (P j)) = cnj (trace (P j))" by (simp add: trace_def adj_def)
    finally have "hs (adj (M j)) (M k) = trace (P j ** P k) + of_real (D * ?c\<^sup>2 - 2 * nu D t * ?c)"
      unfolding S trace_mult by (simp add: D_def power2_eq_square algebra_simps)
    also have "D * ?c\<^sup>2 - 2 * nu D t * ?c = - tau D t" using simplex_shift_root(1)[OF D0 dt tl] by linarith
    finally have "of_real (D + t) * hs (adj (M j)) (M k) = of_real (D + t) * trace (P j ** P k) + of_real ((D + t) * - tau D t)"
      by (simp only: distrib_left of_real_mult)
    moreover have "(D + t) * - tau D t = - t" using dt by (simp add: tau_def)
    ultimately have "of_real (D + t) * hs (adj (M j)) (M k) = of_real (D + t) * trace (P j ** P k) + of_real (- t)" by (simp only:)
    thus ?thesis unfolding H_def product_matrix_def D_def[symmetric] P_def[symmetric] by simp
  qed
  have C: "(\<Sum>k\<in>UNIV. hs A (M k) * cnj (hs B (M k))) = of_real (D / (D + t)) * hs A B" for A B
  proof -
    have "(\<Sum>k\<in>UNIV. hs A (M k) * cnj (hs B (M k))) = (\<Sum>k\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. cnj (A $ fst p $ snd p) * B $ fst q $ snd q * (M k $ fst p $ snd p * cnj (M k $ fst q $ snd q)))"
    proof (rule sum.cong[OF refl])
      fix k
      have a: "hs Q Q' = (\<Sum>p\<in>UNIV. cnj (Q $ fst p $ snd p) * Q' $ fst p $ snd p)" for Q Q' :: "complex ^ 'd ^ 'd" unfolding hs_def sum_pair by simp
      show "hs A (M k) * cnj (hs B (M k)) = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. cnj (A $ fst p $ snd p) * B $ fst q $ snd q * (M k $ fst p $ snd p * cnj (M k $ fst q $ snd q)))"
        unfolding a cnj_sum sum_product by (intro sum.cong refl) (simp add: mult_ac)
    qed
    also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. cnj (A $ fst p $ snd p) * B $ fst q $ snd q * (\<Sum>k\<in>UNIV. M k $ fst p $ snd p * cnj (M k $ fst q $ snd q)))"
      unfolding sum_distrib_left by (rule sum_rotate)
    also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. if p = q then of_real (D / (D + t)) * (cnj (A $ fst p $ snd p) * B $ fst q $ snd q) else 0)"
    proof (intro sum.cong refl)
      fix p q :: "'d \<times> 'd"
      have "(\<Sum>k\<in>UNIV. M k $ fst p $ snd p * cnj (M k $ fst q $ snd q)) = (if fst p = fst q \<and> snd p = snd q then of_real (D / (D + t)) else 0)"
        by (rule orthogonal_family_complete[OF o], unfold of_real_eq_0_iff) (use D0 dt in simp)
      thus "cnj (A $ fst p $ snd p) * B $ fst q $ snd q * (\<Sum>k\<in>UNIV. M k $ fst p $ snd p * cnj (M k $ fst q $ snd q))
          = (if p = q then of_real (D / (D + t)) * (cnj (A $ fst p $ snd p) * B $ fst q $ snd q) else 0)" by (simp add: prod_eq_iff)
    qed
    also have "\<dots> = (\<Sum>p\<in>UNIV. of_real (D / (D + t)) * (cnj (A $ fst p $ snd p) * B $ fst p $ snd p))" by simp
    also have "\<dots> = of_real (D / (D + t)) * hs A B" unfolding hs_def sum_pair sum_distrib_left by (simp only: fst_conv snd_conv)
    finally show ?thesis .
  qed
  show "(\<Sum>k\<in>UNIV. (H j k - of_real t) * cnj (H l k - of_real t)) = (if j = l then of_real (D\<^sup>2) else 0)"
  proof -
    have "(\<Sum>k\<in>UNIV. (H j k - of_real t) * cnj (H l k - of_real t)) = of_real ((D + t) * (D + t)) * (\<Sum>k\<in>UNIV. hs (adj (M j)) (M k) * cnj (hs (adj (M l)) (M k)))"
      unfolding e sum_distrib_left by (intro sum.cong refl) (simp add: mult_ac)
    also have "\<dots> = of_real ((D + t) * (D + t) * (D / (D + t))) * hs (adj (M j)) (adj (M l))" unfolding C by (simp only: of_real_mult mult.assoc)
    also have "hs (adj (M j)) (adj (M l)) = hs (M l) (M j)" unfolding hs_def adj_def by (simp add: mult.commute) (rule sum.swap)
    also have "of_real ((D + t) * (D + t) * (D / (D + t))) * hs (M l) (M j) = (if j = l then of_real ((D + t) * (D + t) * (D / (D + t)) * (D / (D + t))) else 0)"
      unfolding o by simp
    also have "(D + t) * (D + t) * (D / (D + t)) * (D / (D + t)) = D\<^sup>2" using dt by (simp add: power2_eq_square)
    finally show ?thesis .
  qed
  show "(\<Sum>k\<in>UNIV. H j k) = of_real (D * (1 + t * D))"
  proof -
    have "(\<Sum>k\<in>UNIV. cinner (y j) (x k) * cinner (y k) (x j)) = of_real (D * nu D t) * cinner (y j) (x j)"
    proof -
      have s: "(\<Sum>k\<in>UNIV. x k $ a * cnj (y k $ b)) = (if a = b then of_real (D * nu D t) else 0)" for a b
        using arg_cong[OF sum_y_x[OF N dt[unfolded D_def] tl[unfolded D_def], of b a], of cnj] by (auto simp: mult.commute D_def split: if_splits)
      have "(\<Sum>k\<in>UNIV. cinner (y j) (x k) * cinner (y k) (x j)) = (\<Sum>k\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (y j $ a) * x j $ b * (x k $ a * cnj (y k $ b)))"
        unfolding cinner_def sum_product by (intro sum.cong refl) (simp only: mult_ac)
      also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (y j $ a) * x j $ b * (\<Sum>k\<in>UNIV. x k $ a * cnj (y k $ b)))"
        unfolding sum_distrib_left by (rule sum_rotate)
      also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if a = b then of_real (D * nu D t) * (cnj (y j $ a) * x j $ b) else 0)"
        unfolding s by (intro sum.cong refl) simp
      also have "\<dots> = of_real (D * nu D t) * cinner (y j) (x j)" by (simp add: cinner_def sum_distrib_left)
      finally show ?thesis .
    qed
    hence "(\<Sum>k\<in>UNIV. H j k) = of_real (D * ((D + t) * (nu D t * nu D t)))"
      unfolding H_def product_matrix_alt sum_distrib_left[symmetric] D_def[symmetric] ND by (simp add: mult_ac)
    thus ?thesis unfolding dn .
  qed
qed

subsection \<open>The conference matrix at $t=-1/d$\<close>

text \<open>Bordering $H$ with a row and a column of ones gives a symmetric complex conference matrix of order $d^2+1$.\<close>

definition bordered :: "('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> 'k option \<Rightarrow> 'k option \<Rightarrow> complex" where
  "bordered H a b = (case (a, b) of (None, None) \<Rightarrow> 0 | (None, Some k) \<Rightarrow> 1 | (Some j, None) \<Rightarrow> 1 | (Some j, Some k) \<Rightarrow> H j k)"

lemma sum_option: "(\<Sum>a\<in>UNIV. f a) = f None + (\<Sum>k\<in>UNIV. f (Some k))" for f :: "'k::finite option \<Rightarrow> complex"
  unfolding UNIV_option_conv by (subst sum.insert) (auto simp: sum.reindex)

lemma bordered_gram:
  fixes H :: "'k::finite \<Rightarrow> 'k \<Rightarrow> complex"
  assumes "\<And>j. (\<Sum>k\<in>UNIV. H j k) = 0" and "\<And>j l. (\<Sum>k\<in>UNIV. H j k * cnj (H l k)) = (if j = l then of_nat CARD('k) else 0) - 1"
  shows "(\<Sum>c\<in>UNIV. bordered H a c * cnj (bordered H b c)) = (if a = b then of_nat CARD('k) else 0)"
proof -
  have "(\<Sum>k\<in>UNIV. cnj (H j k)) = 0" for j unfolding cnj_sum[symmetric] assms(1) by simp
  thus ?thesis unfolding sum_option using assms by (cases a; cases b) (simp_all add: bordered_def)
qed

theorem conference_matrix:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  defines "D \<equiv> real CARD('d)"
  assumes N: "normal_decomposition (- 1 / D) x y" and d: "CARD('d) \<ge> 2"
  defines "C \<equiv> bordered (product_matrix (- 1 / D) x y)"
  shows "C a b = C b a" and "C a a = 0" and "a \<noteq> b \<Longrightarrow> cmod (C a b) = 1"
    and "(\<Sum>c\<in>UNIV. C a c * cnj (C b c)) = (if a = b then of_real (D\<^sup>2) else 0)"
proof -
  let ?H = "product_matrix (- 1 / D) x y"
  have D: "D \<ge> 2" using d by (simp add: D_def)
  have t: "- 1 / D \<noteq> 0" "- 1 / D < 1" "- 1 \<le> - 1 / D * D" and z: "1 + - 1 / D * D = 0" using D by (simp_all add: field_simps)
  have tl: "- 1 \<le> - 1 / D * real CARD('d)" using t(3) by (simp only: D_def)
  note P = product_matrix_properties[OF N t(1,2) tl d, folded D_def, unfolded z]
  have row: "(\<Sum>k\<in>UNIV. ?H j k) = 0" for j using P(5)[of j] by simp
  have row': "(\<Sum>k\<in>UNIV. cnj (?H j k)) = 0" for j unfolding cnj_sum[symmetric] row by simp
  have gram: "(\<Sum>k\<in>UNIV. ?H j k * cnj (?H l k)) = (if j = l then of_real (D\<^sup>2) else 0) - 1" for j l
  proof -
    let ?t = "complex_of_real (- 1 / D)"
    have "(\<Sum>k\<in>UNIV. (?H j k - ?t) * cnj (?H l k - ?t)) = (\<Sum>k\<in>UNIV. ?H j k * cnj (?H l k)) - ?t * (\<Sum>k\<in>UNIV. ?H j k) - ?t * (\<Sum>k\<in>UNIV. cnj (?H l k)) + (\<Sum>k\<in>(UNIV :: ('d \<times> 'd) set). ?t * ?t)"
      unfolding sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric] by (intro sum.cong refl) (simp add: algebra_simps)
    also have "(\<Sum>k\<in>(UNIV :: ('d \<times> 'd) set). ?t * ?t) = of_real (D * D * (- 1 / D * (- 1 / D)))" by (simp add: D_def)
    also have "D * D * (- 1 / D * (- 1 / D)) = 1" using D by simp
    finally show ?thesis unfolding P(4) row row' by (simp add: algebra_simps)
  qed
  show "C a b = C b a" unfolding C_def bordered_def using P(1) by (auto split: option.split)
  show "C a a = 0" unfolding C_def bordered_def using P(2) by (auto split: option.split)
  show "cmod (C a b) = 1" if "a \<noteq> b" unfolding C_def bordered_def using that P(3) by (auto split: option.split)
  show "(\<Sum>c\<in>UNIV. C a c * cnj (C b c)) = (if a = b then of_real (D\<^sup>2) else 0)"
  proof -
    have card: "complex_of_real (D\<^sup>2) = of_nat CARD('d \<times> 'd)" by (simp add: D_def power2_eq_square)
    show ?thesis unfolding C_def card by (rule bordered_gram) (use row gram in \<open>simp_all only: card\<close>)
  qed
qed

subsection \<open>The absolute values of the inner products\<close>

theorem squared_overlaps:
  fixes t :: real
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  defines "D \<equiv> real CARD('d)" and "A \<equiv> \<lambda>j k. (cmod (cinner (x j) (x k)))\<^sup>2" and "B \<equiv> \<lambda>j k. (cmod (cinner (y j) (y k)))\<^sup>2"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * D" and d: "CARD('d) \<ge> 2"
  shows "j \<noteq> k \<Longrightarrow> A j k * B j k = (tau D t)\<^sup>2"
    and "(\<Sum>m\<in>UNIV. A j m * B m k) = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2)"
proof -
  have D2: "2 \<le> D" using d by (simp add: D_def)
  have tm: "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * D \<le> (- 1) * D" using D2 by (intro mult_right_mono) auto
    thus False using tl D2 by linarith
  qed
  have dt: "D + t > 0" using tm D2 by linarith
  have t2: "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
  note R = normal_relations[OF N t0 t2 dt[unfolded D_def], folded D_def]
  note ND = normal_decompositionD[OF N, folded D_def]
  have sym: "cmod (cinner u v) = cmod (cinner v u)" for u v :: "complex ^ 'd" by (subst cinner_commute) simp
  show "A j k * B j k = (tau D t)\<^sup>2" if jk: "j \<noteq> k"
  proof -
    have "(cmod (cinner (x j) (x k) * cinner (y k) (y j)))\<^sup>2 = (tau D t)\<^sup>2" unfolding ND(4)[OF jk] by simp
    thus ?thesis unfolding A_def B_def sym[of "y j" "y k"] by (simp add: norm_mult power_mult_distrib)
  qed
  have nu2: "(nu D t)\<^sup>2 = (1 + t * D) / (D + t)" unfolding nu_def using dt tl by simp
  have c: "(cmod (cinner (x j) (y k)))\<^sup>2 = (if j = k then (1 + t * D) / (D + t) else 1 / (D + t))"
  proof (cases "j = k")
    case True
    thus ?thesis unfolding sym[of "x j" "y k"] using ND(3)[of k] nu2 by simp
  qed (use R(3) in simp)
  have sq: "complex_of_real ((cmod (cinner u v))\<^sup>2) = cinner u v * cinner v u" for u v :: "complex ^ 'd"
    unfolding complex_norm_square by (simp only: cinner_commute[of v u, symmetric])
  define f where "f p = cnj (x j $ fst p) * cnj (y k $ snd p)" for p :: "'d \<times> 'd"
  let ?Z = "\<lambda>m p. x m $ fst p * y m $ snd p" and ?w = "complex_of_real (D / (D + t))"
  have fz: "cinner (x j) (x m) * cinner (y k) (y m) = (\<Sum>p\<in>UNIV. f p * ?Z m p)" for m
    unfolding cinner_def sum_product sum_pair f_def by (intro sum.cong refl) simp
  have AB: "complex_of_real (A j m * B m k) = (\<Sum>p\<in>UNIV. f p * ?Z m p) * cnj (\<Sum>p\<in>UNIV. f p * ?Z m p)" for m
  proof -
    have "complex_of_real (A j m * B m k) = (cinner (x j) (x m) * cinner (x m) (x j)) * (cinner (y m) (y k) * cinner (y k) (y m))"
      unfolding A_def B_def of_real_mult sq ..
    also have "\<dots> = (cinner (x j) (x m) * cinner (y k) (y m)) * cnj (cinner (x j) (x m) * cinner (y k) (y m))"
      unfolding complex_cnj_mult cinner_commute[of "x m" "x j", symmetric] cinner_commute[of "y m" "y k", symmetric] by (simp only: mult_ac)
    finally show ?thesis unfolding fz .
  qed
  have T: "(\<Sum>m\<in>UNIV. ?Z m p * cnj (?Z m q)) = ?w * ((if p = q then 1 else 0) + of_real t * (if q = prod.swap p then 1 else 0))" for p q :: "'d \<times> 'd"
  proof -
    obtain a b c e where pq: "p = (a, b)" "q = (c, e)" by (cases p; cases q) blast
    have "(\<Sum>m\<in>UNIV. ?Z m p * cnj (?Z m q)) = (\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))"
      unfolding pq by (intro sum.cong refl) (simp add: mult_ac)
    also have "\<dots> = ?w * ((if p = q then 1 else 0) + of_real t * (if q = prod.swap p then 1 else 0))"
      unfolding normal_tensor_sum[OF N dt[unfolded D_def], folded D_def] pq by (rule arg_cong[of _ _ "(*) ?w"]) auto
    finally show ?thesis .
  qed
  have "complex_of_real (\<Sum>m\<in>UNIV. A j m * B m k) = (\<Sum>m\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. f p * cnj (f q) * (?Z m p * cnj (?Z m q)))"
    unfolding of_real_sum AB cnj_sum sum_product by (intro sum.cong refl) (simp add: mult_ac)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. f p * cnj (f q) * (\<Sum>m\<in>UNIV. ?Z m p * cnj (?Z m q)))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (if p = q then ?w * (f p * cnj (f q)) else 0) + (if q = prod.swap p then ?w * of_real t * (f p * cnj (f q)) else 0))"
    unfolding T by (intro sum.cong refl) (simp add: algebra_simps)
  also have "\<dots> = ?w * (\<Sum>p\<in>UNIV. f p * cnj (f p)) + ?w * of_real t * (\<Sum>p\<in>UNIV. f p * cnj (f (prod.swap p)))"
    unfolding sum.distrib sum_distrib_left by simp
  also have "(\<Sum>p\<in>UNIV. f p * cnj (f p)) = 1"
  proof -
    have "(\<Sum>p\<in>UNIV. f p * cnj (f p)) = cinner (x j) (x j) * cinner (y k) (y k)"
      unfolding cinner_def sum_product sum_pair f_def by (intro sum.cong refl) (simp add: mult_ac)
    thus ?thesis unfolding ND by simp
  qed
  also have "(\<Sum>p\<in>UNIV. f p * cnj (f (prod.swap p))) = of_real ((cmod (cinner (x j) (y k)))\<^sup>2)"
    unfolding sq unfolding cinner_def sum_product sum_pair f_def by (intro sum.cong refl) (simp add: mult_ac)
  finally have "complex_of_real (\<Sum>m\<in>UNIV. A j m * B m k) = of_real (D / (D + t) * (1 + t * (cmod (cinner (x j) (y k)))\<^sup>2))"
    by (simp add: distrib_left)
  hence "(\<Sum>m\<in>UNIV. A j m * B m k) = D / (D + t) * (1 + t * (cmod (cinner (x j) (y k)))\<^sup>2)" by (simp only: of_real_eq_iff)
  also have "\<dots> = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2)"
  proof -
    define r where "r = 1 / (D + t)"
    have r: "r * (D + t) = 1" using dt by (simp add: r_def)
    have i: "D / (D + t) = D * r" "tau D t = t * r" "(1 + t * D) / (D + t) = (1 + t * D) * r" "1 / (D + t) = r" by (simp_all add: r_def tau_def)
    show ?thesis
    proof (cases "j = k")
      case True
      have "D * r * (1 + t * ((1 + t * D) * r)) = D\<^sup>2 * (t * r)\<^sup>2 + (1 - (t * r)\<^sup>2)" using r by algebra
      thus ?thesis unfolding c i using True by simp
    next
      case False
      have "D * r * (1 + t * r) = 1 - (t * r)\<^sup>2" using r by algebra
      thus ?thesis unfolding c i using False by simp
    qed
  qed
  finally show "(\<Sum>m\<in>UNIV. A j m * B m k) = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2)" .
qed

end

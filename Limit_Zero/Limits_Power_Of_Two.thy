theory Limits_Power_Of_Two
  imports Linked_Orbit_Bases Limits_Of_Decompositions
begin

section \<open>Limits at $t\to0$ in dimension $2^n$\<close>

lemma square_decomposition_of_sum:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "\<And>X. depolarizing_map t X = (\<Sum>k\<in>UNIV. outer (x k) (y k) ** X ** adj (outer (x k) (y k)))"
  shows "square_decomposition t x y"
  unfolding square_decomposition_def
proof (intro allI)
  fix i j k l
  obtain ks :: "('d \<times> 'd) list" where ks: "distinct ks" "set ks = UNIV" using finite_distinct_list[OF finite_class.finite_UNIV] by blast
  have "rank_one_kraus (depolarizing_map t) (map (\<lambda>k. outer (x k) (y k)) ks)"
    unfolding rank_one_kraus_def
  proof (intro conjI allI ballI)
    fix X show "depolarizing_map t X = (\<Sum>R\<leftarrow>map (\<lambda>k. outer (x k) (y k)) ks. R ** X ** adj R)"
      unfolding S map_map comp_def sum.distinct_set_conv_list[OF ks(1), symmetric] ks(2) ..
  qed auto
  note E = rank_one_kraus_entries[OF this]
  have "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l))) = (\<Sum>m\<in>set ks. outer (x m) (y m) $ i $ l * cnj (outer (x m) (y m) $ k $ j))"
    unfolding ks(2) by (rule sum.cong) (simp_all add: outer_def mult_ac)
  also have "\<dots> = (\<Sum>R\<leftarrow>map (\<lambda>k. outer (x k) (y k)) ks. R $ i $ l * cnj (R $ k $ j))"
    unfolding sum.distinct_set_conv_list[OF ks(1)] map_map comp_def ..
  also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" by (rule E)
  finally show "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l))) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" .
qed

lemma special_vector_norm:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>"
  shows "cinner (special_vector z c) (special_vector z c) = of_real (real CARD('d) + 2 * Re c + (cmod c)\<^sup>2)"
proof -
  note D = binary_groupD[OF G]
  have z1: "\<omega> b z = 1" for b using D(5)[of b z z] D(3)[of z] D(7)[of b z] by auto
  have o: "pauli_orbit p \<omega> z z w = w" for w by (simp add: pauli_orbit_def vec_eq_iff D(3) D(6)[of z] z1)
  have "c + cnj c = of_real (2 * Re c)" "c * cnj c = of_real ((cmod c)\<^sup>2)" by (simp add: complex_add_cnj, simp only: complex_norm_square)
  thus ?thesis using special_vector_orbit[OF G, of c z z] unfolding o by (simp add: z1 add.assoc)
qed

lemma pauli_orbit_norm:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>"
  shows "cinner (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b x) = cinner x x"
proof -
  note D = binary_groupD[OF G]
  have s: "complex_of_real (\<omega> b u) * of_real (\<omega> b u) = 1" for u using D(7)[of b u] by auto
  have "cinner (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b x) = (\<Sum>u\<in>UNIV. cnj (x $ p u a) * x $ p u a)"
    unfolding cinner_def pauli_orbit_def vec_lambda_beta
  proof (rule sum.cong[OF refl])
    fix u
    have "cnj (of_real (\<omega> b (p u a)) * x $ p u a) * (of_real (\<omega> b (p u a)) * x $ p u a) = (of_real (\<omega> b (p u a)) * of_real (\<omega> b (p u a))) * (cnj (x $ p u a) * x $ p u a)" by simp
    thus "cnj (of_real (\<omega> b (p u a)) * x $ p u a) * (of_real (\<omega> b (p u a)) * x $ p u a) = cnj (x $ p u a) * x $ p u a" unfolding s by simp
  qed
  also have "\<dots> = cinner x x" unfolding cinner_def by (rule shift_sum[OF G])
  finally show ?thesis .
qed

lemma tendsto_orbit_vector:
  fixes c :: "nat \<Rightarrow> complex" and r :: "nat \<Rightarrow> real"
  assumes "c \<longlonglongrightarrow> c0" and "r \<longlonglongrightarrow> r0"
  shows "(\<lambda>n. pauli_orbit p \<omega> a b (r n *\<^sub>R special_vector z (c n))) \<longlonglongrightarrow> pauli_orbit p \<omega> a b (r0 *\<^sub>R special_vector z c0)"
proof (rule vec_tendstoI)
  fix i
  have s: "(\<lambda>n. special_vector z (c n) $ j) \<longlonglongrightarrow> special_vector z c0 $ j" for j
    unfolding special_vector_def vec_lambda_beta by (cases "j = z") (simp_all add: tendsto_add assms(1))
  show "(\<lambda>n. pauli_orbit p \<omega> a b (r n *\<^sub>R special_vector z (c n)) $ i) \<longlonglongrightarrow> pauli_orbit p \<omega> a b (r0 *\<^sub>R special_vector z c0) $ i"
    unfolding pauli_orbit_def vec_lambda_beta vector_scaleR_component by (intro tendsto_mult tendsto_const tendsto_scaleR assms(2) s)
qed

text \<open>For $d=2^n\ge8$ there are limits at $t\to0$ for which the $x_k$ lie in one orthonormal basis, up to
phases, and any two of the bases formed by the $y_k$ are linked.\<close>

theorem complete_graph_limit_power_of_two:
  assumes cd: "CARD('d::finite) = 2 ^ n" and n: "n \<ge> 3"
  shows "\<exists>t x y X Y (e :: 'd \<Rightarrow> complex ^ 'd) (a :: 'd \<times> 'd \<Rightarrow> 'd). decomposition_limit t x y X Y \<and> (\<forall>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<and>
    (\<forall>k. \<exists>c. cmod c = 1 \<and> X k = c *s e (a k)) \<and> (\<forall>i p. i \<noteq> p \<longrightarrow> linked (fibre a) Y i p)"
proof -
  obtain p and z :: 'd and \<omega> where G: "binary_group p z \<omega>" using binary_group_exists[OF cd] by blast
  note D = binary_groupD[OF G]
  define k where "k = real CARD('d) / 4"
  have "(2 :: nat) ^ 3 \<le> 2 ^ n" using n by (intro power_increasing) simp_all
  hence c8: "8 \<le> CARD('d)" using cd by simp
  hence k: "2 \<le> k" and d: "real CARD('d) = 4 * k" by (simp_all add: k_def)
  define h where "h m = k - 1 / real (m + 2)" for m
  have h: "k - 2 < h m" "h m < k" for m
  proof -
    have "1 / real (m + 2) < 2" by (simp add: field_simps)
    thus "k - 2 < h m" "h m < k" unfolding h_def by simp_all
  qed
  define E where "E m = (k - h m) * (k + h m)" for m
  define C where "C m = Complex (h m - k) (sqrt (E m * (h m - k + 2) / (h m + k - 2)))" for m
  define C' where "C' m = Complex (- (k + h m)) (sqrt (E m * (h m + k - 2) / (h m - k + 2)))" for m
  define N where "N m = 4 * k + 2 * Re (C m) + (cmod (C m))\<^sup>2" for m
  define N' where "N' m = 4 * k + 2 * Re (C' m) + (cmod (C' m))\<^sup>2" for m
  define t where "t m = E m * ((h m + k - 2) * (h m - k + 2)) / (4 * (k - 1) * (h m)\<^sup>2)" for m
  note P = special_parameters[OF k h(1) less_imp_le[OF h(2)], folded E_def, folded C_def C'_def, folded N_def N'_def t_def]
  have dt: "0 < real CARD('d) + t m" for m using P(8)[OF h(2), of m] k unfolding d by simp
  define x where "x m q = pauli_orbit p \<omega> (fst q) (snd q) ((1 / sqrt (N m)) *\<^sub>R special_vector z (C m))" for m and q :: "'d \<times> 'd"
  define y where "y m q = pauli_orbit p \<omega> (fst q) (snd q) ((1 / sqrt (N' m)) *\<^sub>R special_vector z (C' m))" for m and q :: "'d \<times> 'd"
  have nx: "cinner (x m q) (x m q) = 1" and ny: "cinner (y m q) (y m q) = 1" for m q
  proof -
    have "1 / sqrt (N m) * (1 / sqrt (N m)) * N m = 1" "1 / sqrt (N' m) * (1 / sqrt (N' m)) * N' m = 1" using P(5,6)[of m] by simp_all
    thus "cinner (x m q) (x m q) = 1" "cinner (y m q) (y m q) = 1"
      unfolding x_def y_def pauli_orbit_norm[OF G] cinner_scale special_vector_norm[OF G] d N_def[symmetric] N'_def[symmetric] of_real_mult[symmetric] by simp_all
  qed
  have W: "weighted_decomposition (t m) (x m) (y m) (\<lambda>_. (real CARD('d) + t m) / real CARD('d))" for m
    unfolding weighted_decomposition_def
  proof (intro conjI allI)
    let ?s = "sqrt ((real CARD('d) + t m) / real CARD('d))"
    show "square_decomposition (t m) (\<lambda>q. of_real ?s *s x m q) (y m)"
    proof (rule square_decomposition_of_sum)
      fix X :: "complex ^ 'd ^ 'd"
      have o: "outer (of_real ?s *s x m q) (y m q) = ?s *\<^sub>R outer (x m q) (y m q)" for q
        by (simp add: outer_def vec_eq_iff scaleR_conv_of_real[where 'a = complex] mult_ac)
      have "depolarizing_map (t m) X = (\<Sum>(a, b)\<in>UNIV. (let R = ?s *\<^sub>R outer (x m (a, b)) (y m (a, b)) in R ** X ** adj R))"
        unfolding x_def y_def fst_conv snd_conv
      proof (rule special_vector_sum[OF G, where K = "4 * E m" and N = "N m" and N' = "N' m"])
        show "(real CARD('d) + 2 * Re (C m)) * (real CARD('d) + 2 * Re (C' m)) = 4 * E m" "t m * (N m * N' m) = (real CARD('d) + t m) * (4 * E m)"
          unfolding d by (rule P(2)[of m], rule P(7)[of m])
        show "N m = real CARD('d) + 2 * Re (C m) + (cmod (C m))\<^sup>2" "N' m = real CARD('d) + 2 * Re (C' m) + (cmod (C' m))\<^sup>2" unfolding d N_def N'_def by (rule refl)+
      qed (rule P(1)[of m] P(3)[of m] P(4)[of m] P(5)[of m] P(6)[of m] dt)+
      also have "\<dots> = (\<Sum>q\<in>UNIV. outer (of_real ?s *s x m q) (y m q) ** X ** adj (outer (of_real ?s *s x m q) (y m q)))"
        unfolding o Let_def by (rule sum.cong[OF refl]) (simp only: case_prod_unfold prod.collapse)
      finally show "depolarizing_map (t m) X = (\<Sum>q\<in>UNIV. outer (of_real ?s *s x m q) (y m q) ** X ** adj (outer (of_real ?s *s x m q) (y m q)))" .
    qed
    show "0 \<le> (real CARD('d) + t m) / real CARD('d)" using dt[of m] by simp
  qed (rule nx ny)+
  have hl: "h \<longlonglongrightarrow> k"
  proof -
    have "(\<lambda>m. k - 1 / real (m + 2)) \<longlonglongrightarrow> k - 0" by (intro tendsto_diff tendsto_const LIMSEQ_ignore_initial_segment[OF lim_1_over_n])
    thus ?thesis unfolding h_def by simp
  qed
  have El: "E \<longlonglongrightarrow> 0"
  proof -
    have "E \<longlonglongrightarrow> (k - k) * (k + k)" unfolding E_def by (intro tendsto_intros hl)
    thus ?thesis by simp
  qed
  have Cl: "C \<longlonglongrightarrow> 0"
  proof -
    have "C \<longlonglongrightarrow> Complex (k - k) (sqrt (0 * (k - k + 2) / (k + k - 2)))" unfolding C_def by (intro tendsto_Complex tendsto_intros hl El) (use k in simp)
    thus ?thesis by (simp add: zero_complex.code)
  qed
  have C'l: "C' \<longlonglongrightarrow> - of_real (real CARD('d) / 2)"
  proof -
    have "C' \<longlonglongrightarrow> Complex (- (k + k)) (sqrt (0 * (k + k - 2) / (k - k + 2)))" unfolding C'_def by (intro tendsto_Complex tendsto_intros hl El) simp
    moreover have "Complex (- (k + k)) (sqrt (0 * (k + k - 2) / (k - k + 2))) = - of_real (real CARD('d) / 2)" unfolding d by (simp add: complex_eq_iff)
    ultimately show ?thesis by simp
  qed
  have tl: "t \<longlonglongrightarrow> 0"
  proof -
    have "t \<longlonglongrightarrow> 0 * ((k + k - 2) * (k - k + 2)) / (4 * (k - 1) * k\<^sup>2)" unfolding t_def by (intro tendsto_intros hl El) (use k in simp)
    thus ?thesis by simp
  qed
  define r r' where "r = 1 / sqrt (4 * k)" and "r' = 1 / sqrt (4 * k + 2 * Re (- of_real (real CARD('d) / 2)) + (cmod (- of_real (real CARD('d) / 2)))\<^sup>2)"
  have Nl: "(\<lambda>m. 1 / sqrt (N m)) \<longlonglongrightarrow> r"
  proof -
    have "(\<lambda>m. 1 / sqrt (N m)) \<longlonglongrightarrow> 1 / sqrt (4 * k + 2 * Re 0 + (cmod 0)\<^sup>2)" unfolding N_def by (intro tendsto_intros Cl) (use k in simp)
    thus ?thesis unfolding r_def by simp
  qed
  have N'l: "(\<lambda>m. 1 / sqrt (N' m)) \<longlonglongrightarrow> r'"
  proof -
    have "4 * k + 2 * Re (- of_real (real CARD('d) / 2)) + (cmod (- complex_of_real (real CARD('d) / 2)))\<^sup>2 = 4 * k\<^sup>2"
      unfolding norm_minus_cancel norm_of_real d by (simp add: power2_eq_square)
    hence "sqrt (4 * k + 2 * Re (- of_real (real CARD('d) / 2)) + (cmod (- complex_of_real (real CARD('d) / 2)))\<^sup>2) \<noteq> 0" using k by simp
    thus ?thesis unfolding N'_def r'_def by (intro tendsto_intros C'l)
  qed
  define e :: "'d \<Rightarrow> complex ^ 'd" where "e b = (\<chi> i. of_real (r * \<omega> b i))" for b
  define X where "X q = pauli_orbit p \<omega> (fst q) (snd q) (r *\<^sub>R special_vector z 0)" for q :: "'d \<times> 'd"
  define Y where "Y q = pauli_orbit p \<omega> (fst q) (snd q) (r' *\<^sub>R special_vector z (- of_real (real CARD('d) / 2)))" for q :: "'d \<times> 'd"
  have "decomposition_limit t x y X Y"
    unfolding decomposition_limit_def
  proof (intro conjI allI)
    show "t m \<noteq> 0" for m using P(8)[OF h(2), of m] by simp
    show "\<exists>w. weighted_decomposition (t m) (x m) (y m) w" for m using W by blast
    show "t \<longlonglongrightarrow> 0" by (rule tl)
    show "(\<lambda>m. x m q) \<longlonglongrightarrow> X q" "(\<lambda>m. y m q) \<longlonglongrightarrow> Y q" for q
      unfolding x_def y_def X_def Y_def by (rule tendsto_orbit_vector[OF Cl Nl], rule tendsto_orbit_vector[OF C'l N'l])
  qed
  moreover have "cinner (e i) (e j) = (if i = j then 1 else 0)" for i j
  proof -
    have rr: "r * r * (4 * k) = 1" unfolding r_def using k by simp
    have "p i j = z \<longleftrightarrow> i = j" using D(1-4) by metis
    moreover have "cinner (e i) (e j) = of_real (r * r * (\<Sum>u\<in>UNIV. \<omega> u (p i j)))"
      unfolding cinner_def e_def vec_lambda_beta D(5) sum_distrib_left of_real_sum by (rule sum.cong[OF refl]) (simp add: D(6)[of _ i] D(6)[of _ j] mult_ac)
    moreover have "complex_of_real (r * r * (4 * k)) = 1" unfolding rr by simp
    ultimately show ?thesis unfolding character_sum[OF G] d by (cases "i = j") (simp_all only: if_True if_False mult_zero_right of_real_0 refl)
  qed
  moreover have "\<exists>c. cmod c = 1 \<and> X q = c *s e (snd q)" for q
  proof (intro exI conjI)
    show "cmod (of_real (\<omega> (snd q) (fst q))) = 1" using D(7)[of "snd q" "fst q"] by auto
    show "X q = of_real (\<omega> (snd q) (fst q)) *s e (snd q)"
      unfolding X_def e_def pauli_orbit_def special_vector_def vec_eq_iff by (simp add: D(5) scaleR_conv_of_real[where 'a = complex] mult_ac)
  qed
  moreover have "linked (fibre snd) Y i j" if ij: "i \<noteq> j" for i j
    unfolding linked_def
  proof (intro exI conjI allI)
    have m: "B *v Y (a, b) = \<beta> *s Y (a, b)" if "B *v pauli_orbit p \<omega> a b (special_vector z (- of_real (real CARD('d) / 2))) = \<beta> *s pauli_orbit p \<omega> a b (special_vector z (- of_real (real CARD('d) / 2)))" for B \<beta> a b
    proof -
      let ?w = "pauli_orbit p \<omega> a b (special_vector z (- of_real (real CARD('d) / 2)))"
      have Y: "Y (a, b) = of_real r' *s ?w" unfolding Y_def fst_conv snd_conv pauli_orbit_scale by (simp add: vec_eq_iff scaleR_conv_of_real[where 'a = complex])
      have "B *v (of_real r' *s ?w) = of_real r' *s (B *v ?w)" by (simp add: vec_eq_iff matrix_vector_mult_def sum_distrib_left mult_ac)
      thus ?thesis unfolding Y that by (simp add: vec_eq_iff mult_ac)
    qed
    show "diagonal_on (fibre snd i) Y (orbit_reflection \<omega> i j)" unfolding diagonal_on_def fibre_def
      using m[OF orbit_reflection_eigenvector[OF G ij]] by fastforce
    show "diagonal_on (fibre snd j) Y (orbit_reflection \<omega> i j)" unfolding diagonal_on_def fibre_def orbit_reflection_commute[of \<omega> i j]
      using m[OF orbit_reflection_eigenvector[OF G ij[symmetric]]] by fastforce
    show "orbit_reflection \<omega> i j \<noteq> mscale c (mat 1)" for c by (rule orbit_reflection_not_scalar[OF G ij]) (use c8 in simp)
  qed
  ultimately show ?thesis by blast
qed

end

theory Two_Value_Orbits
  imports Pauli_Orbits
begin

section \<open>Orbits of vectors with one special coordinate\<close>

text \<open>The vector $(1+c,1,\dots,1)$, where the first coordinate belongs to the neutral element.\<close>

definition special_vector :: "'d \<Rightarrow> complex \<Rightarrow> complex ^ 'd" where
  "special_vector z c = (\<chi> i. if i = z then 1 + c else 1)"

lemma special_vector_orbit:
  assumes G: "binary_group p (z :: 'd::finite) \<omega>"
  shows "cinner (special_vector z c) (pauli_orbit p \<omega> m b (special_vector z c))
     = (if b = z then of_nat CARD('d) else 0) + c + of_real (\<omega> b m) * cnj c + (if m = z then c * cnj c else 0)"
proof -
  note D = binary_groupD[OF G]
  have z1: "\<omega> b z = 1" for b using D(5)[of b z z] D(3)[of z] D(7)[of b z] by auto
  have wm: "p w m = z \<longleftrightarrow> w = m" for w using D(1-4) by metis
  have "of_real (\<omega> b w) * (special_vector z c $ w * cnj (special_vector z c $ p w m))
      = of_real (\<omega> b w) + (if w = z then of_real (\<omega> b w) * c else 0) + (if w = m then of_real (\<omega> b w) * cnj c else 0) + (if w = z then (if m = z then of_real (\<omega> b w) * (c * cnj c) else 0) else 0)" for w
    unfolding special_vector_def vec_lambda_beta wm by (simp add: algebra_simps)
  hence "cinner (special_vector z c) (pauli_orbit p \<omega> m b (special_vector z c))
      = of_real (\<Sum>w\<in>UNIV. \<omega> b w) + of_real (\<omega> b z) * c + of_real (\<omega> b m) * cnj c + (if m = z then of_real (\<omega> b z) * (c * cnj c) else 0)"
    unfolding orbit_fourier[OF G] by (simp add: sum.distrib)
  also have "(\<Sum>w\<in>UNIV. \<omega> b w) = (\<Sum>w\<in>UNIV. \<omega> w b)" by (intro sum.cong refl D(6))
  finally show ?thesis unfolding character_sum[OF G] z1 by simp
qed

lemma pauli_orbit_scale: "pauli_orbit p \<omega> a b (r *\<^sub>R x) = r *\<^sub>R pauli_orbit p \<omega> a b x"
  by (simp add: pauli_orbit_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)

lemma cinner_scale: "cinner (r *\<^sub>R x) (s *\<^sub>R y) = of_real (r * s) * cinner x y"
  unfolding cinner_def sum_distrib_left by (intro sum.cong refl) (simp add: scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)

theorem special_vector_sum:
  fixes c c' :: complex and t K N N' :: real
  assumes G: "binary_group p (z :: 'd::finite) \<omega>"
    and 1: "(2 * Re c + (cmod c)\<^sup>2) * (2 * Re c' + (cmod c')\<^sup>2) = K" and 2: "(real CARD('d) + 2 * Re c) * (real CARD('d) + 2 * Re c') = K"
    and 3: "(\<exists>a b. a \<noteq> z \<and> b \<noteq> z \<and> \<omega> b a = 1) \<Longrightarrow> 4 * Re c * Re c' = K" and 4: "4 * Im c * Im c' = K"
    and N: "N = real CARD('d) + 2 * Re c + (cmod c)\<^sup>2" "N' = real CARD('d) + 2 * Re c' + (cmod c')\<^sup>2" "N > 0" "N' > 0"
    and t: "t * (N * N') = (real CARD('d) + t) * K" and dt: "real CARD('d) + t > 0"
  shows "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD('d) + t) / real CARD('d)) *\<^sub>R
      outer (pauli_orbit p \<omega> a b ((1 / sqrt N) *\<^sub>R special_vector z c)) (pauli_orbit p \<omega> a b ((1 / sqrt N') *\<^sub>R special_vector z c')) in R ** X ** adj R))"
proof -
  let ?D = "real CARD('d)" and ?u = "special_vector z c" and ?v = "special_vector z c'"
  define x y where "x = (1 / sqrt N) *\<^sub>R ?u" and "y = (1 / sqrt N') *\<^sub>R ?v"
  note D = binary_groupD[OF G]
  have z1: "\<omega> b z = 1" "\<omega> z b = 1" for b using D(5)[of b z z] D(3)[of z] D(7)[of b z] D(6)[of b z] by auto
  have cc: "c + cnj c = of_real (2 * Re c)" "c * cnj c = of_real ((cmod c)\<^sup>2)" "c - cnj c = of_real (2 * Im c) * \<i>" for c :: complex
    by (simp add: complex_add_cnj, simp only: complex_norm_square, simp add: complex_eq_iff)
  have self: "cinner ?u ?u = of_real N" "cinner ?v ?v = of_real N'"
  proof -
    have o: "pauli_orbit p \<omega> z z w = w" for w by (simp add: pauli_orbit_def vec_eq_iff D(3) z1)
    have "cinner (special_vector z c) (special_vector z c) = of_real (?D + 2 * Re c + (cmod c)\<^sup>2)" for c
      using special_vector_orbit[OF G, of c z z] cc(1,2)[of c] unfolding o by (simp add: z1 add.assoc)
    thus "cinner ?u ?u = of_real N" "cinner ?v ?v = of_real N'" unfolding N by blast+
  qed
  have H: "cinner ?u (pauli_orbit p \<omega> a b ?u) * cnj (cinner ?v (pauli_orbit p \<omega> a b ?v)) = of_real K" if ne: "(a, b) \<noteq> (z, z)" for a b
  proof -
    consider "a = z" "b \<noteq> z" | "a \<noteq> z" "b = z" | "a \<noteq> z" "b \<noteq> z" "\<omega> b a = 1" | "a \<noteq> z" "b \<noteq> z" "\<omega> b a = - 1" using ne D(7)[of b a] by blast
    thus ?thesis
    proof cases
      case 1
      have "cinner (special_vector z c) (pauli_orbit p \<omega> a b (special_vector z c)) = of_real (2 * Re c + (cmod c)\<^sup>2)" for c
        unfolding special_vector_orbit[OF G] using 1 cc(1,2)[of c] by (simp add: z1)
      thus ?thesis unfolding assms(2)[symmetric] by simp
    next
      case 2
      have "cinner (special_vector z c) (pauli_orbit p \<omega> a b (special_vector z c)) = of_real (?D + 2 * Re c)" for c
        unfolding special_vector_orbit[OF G] using 2 cc(1)[of c] by (simp add: z1 add.assoc)
      thus ?thesis unfolding assms(3)[symmetric] by simp
    next
      case 3
      have "cinner (special_vector z c) (pauli_orbit p \<omega> a b (special_vector z c)) = of_real (2 * Re c)" for c
        unfolding special_vector_orbit[OF G] using 3 cc(1)[of c] by simp
      moreover have k: "4 * Re c * Re c' = K" by (rule assms(4)) (use 3 in blast)
      ultimately show ?thesis unfolding k[symmetric] by simp
    next
      case 4
      have "cinner (special_vector z c) (pauli_orbit p \<omega> a b (special_vector z c)) = of_real (2 * Im c) * \<i>" for c
        unfolding special_vector_orbit[OF G] using 4 cc(3)[of c] by simp
      thus ?thesis unfolding assms(5)[symmetric] by (simp add: mult_ac)
    qed
  qed
  have NN: "N * N' > 0" using N(3,4) by simp
  have sq: "1 / sqrt N * (1 / sqrt N) = 1 / N" "1 / sqrt N' * (1 / sqrt N') = 1 / N'" using N(3,4) by simp_all
  have nx: "cinner x x = 1" and ny: "cinner y y = 1" unfolding x_def y_def cinner_scale self sq using N(3,4) by simp_all
  have "K / (N * N') = t / (?D + t)"
    by (subst frac_eq_eq) (use t N(3,4) dt in \<open>simp_all add: mult.commute\<close>)
  moreover have "cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y)) = of_real (K / (N * N'))" if "(a, b) \<noteq> (z, z)" for a b
  proof -
    have "cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y))
        = of_real (1 / N * (1 / N')) * (cinner ?u (pauli_orbit p \<omega> a b ?u) * cnj (cinner ?v (pauli_orbit p \<omega> a b ?v)))"
      unfolding x_def y_def pauli_orbit_scale cinner_scale sq by simp
    thus ?thesis unfolding H[OF that] by simp
  qed
  ultimately have O: "cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y)) = of_real (t / (?D + t))" if "(a, b) \<noteq> (z, z)" for a b
    using that by simp
  show ?thesis unfolding x_def[symmetric] y_def[symmetric] by (rule orbit_decomposition[OF G nx ny dt]) (rule O)
qed

theorem special_vector_decomposition:
  fixes c c' :: complex and t K N N' :: real
  assumes G: "binary_group p (z :: 'd::finite) \<omega>"
    and 1: "(2 * Re c + (cmod c)\<^sup>2) * (2 * Re c' + (cmod c')\<^sup>2) = K" and 2: "(real CARD('d) + 2 * Re c) * (real CARD('d) + 2 * Re c') = K"
    and 3: "(\<exists>a b. a \<noteq> z \<and> b \<noteq> z \<and> \<omega> b a = 1) \<Longrightarrow> 4 * Re c * Re c' = K" and 4: "4 * Im c * Im c' = K"
    and N: "N = real CARD('d) + 2 * Re c + (cmod c)\<^sup>2" "N' = real CARD('d) + 2 * Re c' + (cmod c')\<^sup>2" "N > 0" "N' > 0"
    and t: "t * (N * N') = (real CARD('d) + t) * K" and dt: "real CARD('d) + t > 0"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = CARD('d) * CARD('d) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  let ?D = "real CARD('d)"
  define x y where "x = (1 / sqrt N) *\<^sub>R special_vector z c" and "y = (1 / sqrt N') *\<^sub>R special_vector z c'"
  define R where "R m = (case m of (a, b) \<Rightarrow> sqrt ((?D + t) / ?D) *\<^sub>R outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y))" for m
  obtain ms :: "('d \<times> 'd) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[OF finite] by blast
  have "length (map R ms) = CARD('d) * CARD('d)" using distinct_card[OF ms(2)] ms(1) by simp
  moreover have "rank_one_kraus (depolarizing_map t) (map R ms)"
    unfolding rank_one_kraus_def
  proof (intro conjI ballI allI)
    fix M assume "M \<in> set (map R ms)"
    then obtain a b where "M = R (a, b)" by auto
    hence "M = outer (sqrt ((?D + t) / ?D) *\<^sub>R pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y)"
      by (simp add: R_def outer_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
    thus "\<exists>x y. M = outer x y" by blast
  next
    fix X
    have "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((?D + t) / ?D) *\<^sub>R outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) in R ** X ** adj R))"
      unfolding x_def y_def by (rule special_vector_sum[OF G 1 2 3 4 N t dt])
    hence "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))"
      unfolding R_def Let_def by (simp add: case_prod_unfold)
    thus "depolarizing_map t X = (\<Sum>M\<leftarrow>map R ms. M ** X ** adj M)"
      using sum_list_distinct_conv_sum_set[OF ms(2), of "\<lambda>m. R m ** X ** adj (R m)"] ms(1) by (simp add: o_def)
  qed
  ultimately show ?thesis by blast
qed

end

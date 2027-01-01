theory Sic_Dimension_Four
  imports Channel_Paths Pauli_Orbits
begin

section \<open>A SIC in dimension four, and the rank at $t=0$ and $t=1$\<close>

text \<open>The vectors are $(g,1,1,1)$, $(i,g,1,-i)$, $(i,i,g,-1)$, and $(i,1,-i,g)$ with $g=\sqrt{2+\sqrt5}$, and their products
with the rows of a Hadamard matrix.  Their squared norm is $5+\sqrt5$.\<close>

definition sic_entry :: real where "sic_entry = sqrt (2 + sqrt 5)"

definition hadamard_sign :: "4 \<Rightarrow> 4 \<Rightarrow> real" where
  "hadamard_sign b u = (if b = 0 \<or> u = 0 \<or> b = u then 1 else - 1)"

definition base_vector :: "4 \<Rightarrow> 4 \<Rightarrow> complex" where
  "base_vector a u = (if a = u then of_real sic_entry else if a = 0 then 1
     else if u = 0 then \<i> else if a = 1 then (if u = 2 then 1 else - \<i>)
     else if a = 2 then (if u = 1 then \<i> else - 1) else (if u = 1 then 1 else - \<i>))"

definition sic_four :: "4 \<times> 4 \<Rightarrow> complex ^ 4" where
  "sic_four m = (\<chi> u. of_real (hadamard_sign (snd m) u / sqrt (5 + sqrt 5)) * base_vector (fst m) u)"

lemma sic_entry_square: "sic_entry * sic_entry = 2 + sqrt 5"
  unfolding sic_entry_def by (simp add: add_nonneg_nonneg)

lemma hadamard_sign_product: "\<exists>c. (c = 0 \<longleftrightarrow> b = b') \<and> (\<forall>u. hadamard_sign b u * hadamard_sign b' u = hadamard_sign c u)"
proof -
  define third :: "4 \<Rightarrow> 4 \<Rightarrow> 4" where "third b b' = (if b = b' then 0 else if b = 0 then b' else if b' = 0 then b else 2 - b - b')" for b b'
  have "\<forall>b b'. (third b b' = 0 \<longleftrightarrow> b = b') \<and> (\<forall>u. hadamard_sign b u * hadamard_sign b' u = hadamard_sign (third b b') u)"
    unfolding forall_4 by (simp add: hadamard_sign_def third_def)
  thus ?thesis by blast
qed

lemma base_overlap:
  fixes a a' c :: 4
  defines "S \<equiv> \<Sum>u\<in>UNIV. of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u)"
  shows "a = a' \<Longrightarrow> c = 0 \<Longrightarrow> S = of_real (5 + sqrt 5)"
    and "a \<noteq> a' \<or> c \<noteq> 0 \<Longrightarrow> (Re S)\<^sup>2 + (Im S)\<^sup>2 = 6 + 2 * sqrt 5"
proof -
  let ?S = "\<lambda>a a' c. \<Sum>u\<in>UNIV. of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u)"
  define g where "g = sic_entry"
  have g: "g * g = 2 + sqrt 5" unfolding g_def by (rule sic_entry_square)
  have s: "sqrt 5 * sqrt 5 = 5" by simp
  have 1: "\<forall>a. ?S a a 0 = of_real (5 + sqrt 5)"
    unfolding forall_4 sum_4 by (simp add: hadamard_sign_def base_vector_def g_def[symmetric] g flip: of_real_mult)
  have s': "sqrt 5 * (sqrt 5 * x) = 5 * x" and g': "g * (g * x) = 2 * x + sqrt 5 * x" for x
    unfolding mult.assoc[symmetric] g s by (simp_all add: distrib_right)
  note simps = hadamard_sign_def base_vector_def g_def[symmetric] g g' s s' power2_eq_square distrib_left distrib_right left_diff_distrib right_diff_distrib
  have 2: "\<forall>a a' c. a \<noteq> a' \<or> c \<noteq> 0 \<longrightarrow> (Re (?S a a' c))\<^sup>2 + (Im (?S a a' c))\<^sup>2 = 6 + 2 * sqrt 5"
    unfolding forall_4 sum_4 by (intro conjI) (simp_all add: simps)
  show "a = a' \<Longrightarrow> c = 0 \<Longrightarrow> S = of_real (5 + sqrt 5)" using 1 unfolding S_def by blast
  show "a \<noteq> a' \<or> c \<noteq> 0 \<Longrightarrow> (Re S)\<^sup>2 + (Im S)\<^sup>2 = 6 + 2 * sqrt 5" using 2 unfolding S_def by blast
qed

theorem sic_dimension_four: "sic sic_four"
proof -
  define n where "n = 5 + sqrt 5"
  have n0: "0 < n" unfolding n_def by (simp add: add_pos_nonneg)
  have overlap: "\<exists>c. (c = 0 \<longleftrightarrow> b = b') \<and>
      cinner (sic_four (a, b)) (sic_four (a', b')) = of_real (1 / n) * (\<Sum>u\<in>UNIV. of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u))" for a b a' b'
  proof -
    obtain c where c: "c = 0 \<longleftrightarrow> b = b'" "\<And>u. hadamard_sign b u * hadamard_sign b' u = hadamard_sign c u" using hadamard_sign_product by blast
    have q: "hadamard_sign b u / sqrt n * (hadamard_sign b' u / sqrt n) = 1 / n * hadamard_sign c u" for u
      unfolding c(2)[symmetric] using n0 by simp
    have "cinner (sic_four (a, b)) (sic_four (a', b')) = (\<Sum>u\<in>UNIV. of_real (1 / n) * (of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u)))"
      unfolding cinner_def
    proof (intro sum.cong refl)
      fix u
      have "cnj (sic_four (a, b) $ u) * sic_four (a', b') $ u
          = of_real (hadamard_sign b u / sqrt n * (hadamard_sign b' u / sqrt n)) * (cnj (base_vector a u) * base_vector a' u)"
        unfolding sic_four_def n_def[symmetric] vec_lambda_beta fst_conv snd_conv complex_cnj_mult complex_cnj_complex_of_real of_real_mult by (simp only: mult_ac)
      thus "cnj (sic_four (a, b) $ u) * sic_four (a', b') $ u = of_real (1 / n) * (of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u))"
        unfolding q of_real_mult by (simp only: mult.assoc)
    qed
    thus ?thesis using c(1) unfolding sum_distrib_left by blast
  qed
  have "cinner (sic_four k) (sic_four k) = 1" for k
  proof -
    obtain a b where k: "k = (a, b)" by (cases k)
    have "cinner (sic_four k) (sic_four k) = of_real (1 / n) * of_real n"
      using overlap[of b b a a] base_overlap(1)[of a a] unfolding k n_def by auto
    also have "\<dots> = 1" unfolding of_real_mult[symmetric] using n0 by simp
    finally show ?thesis .
  qed
  moreover have "(cmod (cinner (sic_four j) (sic_four k)))\<^sup>2 = 1 / (real CARD(4) + 1)" if jk: "j \<noteq> k" for j k
  proof -
    obtain a b a' b' where p: "j = (a, b)" "k = (a', b')" by (cases j, cases k)
    obtain c where c: "c = 0 \<longleftrightarrow> b = b'"
      and o: "cinner (sic_four j) (sic_four k) = of_real (1 / n) * (\<Sum>u\<in>UNIV. of_real (hadamard_sign c u) * (cnj (base_vector a u) * base_vector a' u))" (is "_ = _ * ?S")
      using overlap[of b b' a a'] unfolding p by blast
    have "a \<noteq> a' \<or> c \<noteq> 0" using jk c unfolding p by blast
    hence S: "(cmod ?S)\<^sup>2 = 6 + 2 * sqrt 5" unfolding cmod_power2 by (rule base_overlap(2))
    have n2: "n\<^sup>2 = 5 * (6 + 2 * sqrt 5)" unfolding n_def power2_sum by simp
    have "0 < 6 + 2 * sqrt 5" by (simp add: add_pos_nonneg)
    moreover have "cmod (of_real (1 / n)) = 1 / n" unfolding norm_of_real using n0 by simp
    ultimately show ?thesis unfolding o norm_mult power_mult_distrib S power_divide n2 by (simp add: power_divide n2)
  qed
  ultimately show ?thesis unfolding sic_def by blast
qed

text \<open>A SIC in dimension $d$ gives a decomposition of $\Phi_1$ with $d^2$ terms.\<close>

lemma rank_from_family:
  fixes R :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes D: "\<And>X. depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))" and R: "\<And>m. \<exists>x y. R m = outer x y" and t: "real CARD('d) + t > 0"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
proof -
  obtain ms :: "('d \<times> 'd) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[OF finite] by blast
  have "length (map R ms) = CARD('d) * CARD('d)" using distinct_card[OF ms(2)] ms(1) by simp
  moreover have "rank_one_kraus (depolarizing_map t) (map R ms)"
    unfolding rank_one_kraus_def
  proof (intro conjI ballI allI)
    fix M assume "M \<in> set (map R ms)"
    thus "\<exists>x y. M = outer x y" using R by auto
  next
    fix X
    show "depolarizing_map t X = (\<Sum>M\<leftarrow>map R ms. M ** X ** adj M)"
      using sum_list_distinct_conv_sum_set[OF ms(2), of "\<lambda>m. R m ** X ** adj (R m)"] ms(1) by (simp add: o_def D)
  qed
  ultimately show ?thesis using entanglement_breaking_rank_square t by blast
qed

theorem square_rank_from_sic:
  fixes s :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes S: "sic s"
  shows "entanglement_breaking_rank (depolarizing_map 1 :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
proof -
  let ?d = "real CARD('d)"
  define r where "r = sqrt ((?d + 1) / ?d)"
  have d0: "0 < ?d" by simp
  have r2: "r * r = (?d + 1) / ?d" unfolding r_def by simp
  have cancel: "of_real (1 / ?d) * (of_real ?d * w) = w" for w :: complex
  proof -
    have "1 / ?d * ?d = 1" using d0 by simp
    thus ?thesis unfolding mult.assoc[symmetric] of_real_mult[symmetric] by (simp only: of_real_1 mult_1_left)
  qed
  show ?thesis
  proof (rule rank_from_family[where R = "\<lambda>m. outer (r *\<^sub>R s m) (s m)"])
    fix X :: "complex ^ 'd ^ 'd"
    show "depolarizing_map 1 X = (\<Sum>m\<in>UNIV. outer (r *\<^sub>R s m) (s m) ** X ** adj (outer (r *\<^sub>R s m) (s m)))"
    proof (rule depolarizing_from_entries)
      fix i j k l
      let ?Q = "\<Sum>m\<in>UNIV. s m $ i * cnj (s m $ k) * (s m $ l * cnj (s m $ j))"
      have I: "of_real (?d + 1) * ?Q = of_real ?d * ((if i = k \<and> l = j then 1 else 0) + (if i = j \<and> l = k then 1 else 0))"
        using sic_identity[OF S, of i k l j] by (simp only: scaleR_conv_of_real of_real_of_nat_eq)
      have "(\<Sum>m\<in>UNIV. outer (r *\<^sub>R s m) (s m) $ i $ j * cnj (outer (r *\<^sub>R s m) (s m) $ k $ l)) = of_real (r * r) * ?Q"
        unfolding sum_distrib_left by (intro sum.cong refl) (simp add: outer_def scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)
      also have "\<dots> = of_real (1 / ?d) * (of_real (?d + 1) * ?Q)" unfolding r2 mult.assoc[symmetric] of_real_mult[symmetric] by simp
      also have "\<dots> = (if i = k \<and> l = j then 1 else 0) + (if i = j \<and> l = k then 1 else 0)"
        unfolding I by (rule cancel)
      finally show "(\<Sum>m\<in>UNIV. outer (r *\<^sub>R s m) (s m) $ i $ j * cnj (outer (r *\<^sub>R s m) (s m) $ k $ l))
          = (if i = k \<and> j = l then 1 else 0) + of_real 1 * (if i = j \<and> k = l then 1 else 0)" by (simp add: eq_commute[of l])
    qed
  qed (auto simp: add_pos_pos)
qed

theorem square_rank_at_zero: "entanglement_breaking_rank (depolarizing_map 0 :: complex ^ 'd ^ 'd::finite \<Rightarrow> _) = CARD('d) * CARD('d)"
proof (rule rank_from_family[where R = "\<lambda>m. outer (axis (fst m) 1) (axis (snd m) 1)"])
  fix X :: "complex ^ 'd ^ 'd"
  show "depolarizing_map 0 X = (\<Sum>m\<in>UNIV. outer (axis (fst m) 1) (axis (snd m) 1) ** X ** adj (outer (axis (fst m) 1) (axis (snd m) 1)))"
  proof (rule depolarizing_from_entries)
    fix i j k l :: 'd
    have "(\<Sum>m\<in>UNIV. outer (axis (fst m) 1) (axis (snd m) 1) $ i $ j * cnj (outer (axis (fst m) 1) (axis (snd m) 1) $ k $ l))
        = (\<Sum>m\<in>UNIV. if m = (i, j) then (if i = k \<and> j = l then 1 else 0) else 0 :: complex)"
      by (intro sum.cong refl) (auto simp: outer_def axis_def)
    thus "(\<Sum>m\<in>UNIV. outer (axis (fst m) 1) (axis (snd m) 1) $ i $ j * cnj (outer (axis (fst m) 1) (axis (snd m) 1) $ k $ l))
        = (if i = k \<and> j = l then 1 else 0) + of_real 0 * (if i = j \<and> k = l then 1 else 0 :: complex)" by simp
  qed
qed auto

corollary rank_sixteen_dimension_four:
  "entanglement_breaking_rank (depolarizing_map 0 :: complex ^ 4 ^ 4 \<Rightarrow> _) = 16"
  "entanglement_breaking_rank (depolarizing_map 1 :: complex ^ 4 ^ 4 \<Rightarrow> _) = 16"
  using square_rank_at_zero[where 'd = 4] square_rank_from_sic[OF sic_dimension_four] by simp_all

end

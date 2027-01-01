theory Conference_Matrix_Three
  imports Dimension_Three Simplex_Decompositions
begin

section \<open>The matrix $H$ of the solution in dimension three at $t=-1/3$\<close>

text \<open>For $\Phi_t(X)=\sum_kR_kXR_k^*$ with $d^2$ terms the matrix is $H_{jk}=d\,\mathrm{Tr}(R_jR_k)$.\<close>

lemma root3_cases: "root3 0 = 1" "root3 2 = - 1 - root3 1" "root3 1 * root3 1 = - 1 - root3 1" "root3 3 = 1" "root3 4 = root3 1" "root3 6 = 1"
  by (simp_all add: root3_def complex_eq_iff)

lemma root3_add: "root3 (a + b) = root3 a * root3 b"
  using exhaust_3[of a] exhaust_3[of b] by (elim disjE) (simp_all add: root3_def complex_eq_iff)

lemma cnj_root3: "cnj (root3 a) = root3 (- a)"
  using exhaust_3[of a] by (elim disjE) (simp_all add: root3_def complex_eq_iff)

definition orbit_three :: "(3 \<Rightarrow> complex) \<Rightarrow> 3 \<times> 3 \<Rightarrow> complex ^ 3" where
  "orbit_three v k = (\<chi> i. root3 (snd k * i) * v (i - fst k))"

lemma orbit_three_inner:
  assumes r: "\<And>i. cnj (y i) = y i"
  shows "cinner (orbit_three y j) (orbit_three x k) = root3 ((snd k - snd j) * fst j) * (\<Sum>i\<in>UNIV. root3 ((snd k - snd j) * i) * (y i * x (i - (fst k - fst j))))"
proof -
  have "cinner (orbit_three y j) (orbit_three x k) = (\<Sum>i\<in>UNIV. root3 ((snd k - snd j) * i) * (y (i - fst j) * x (i - fst k)))"
    unfolding cinner_def orbit_three_def vec_lambda_beta
  proof (rule sum.cong[OF refl])
    fix i
    have "root3 ((snd k - snd j) * i) = root3 (snd k * i) * root3 (- (snd j * i))" unfolding root3_add[symmetric] by (simp add: algebra_simps)
    thus "cnj (root3 (snd j * i) * y (i - fst j)) * (root3 (snd k * i) * x (i - fst k)) = root3 ((snd k - snd j) * i) * (y (i - fst j) * x (i - fst k))"
      by (simp add: r cnj_root3)
  qed
  also have "\<dots> = (\<Sum>i\<in>UNIV. root3 ((snd k - snd j) * (i + fst j)) * (y (i + fst j - fst j) * x (i + fst j - fst k)))"
    by (rule sum.reindex_bij_witness[of _ "\<lambda>i. i + fst j" "\<lambda>i. i - fst j"]) simp_all
  also have "\<dots> = (\<Sum>i\<in>UNIV. root3 ((snd k - snd j) * fst j) * (root3 ((snd k - snd j) * i) * (y i * x (i - (fst k - fst j)))))"
  proof (rule sum.cong[OF refl])
    fix i
    have "i + fst j - fst j = i" "i + fst j - fst k = i - (fst k - fst j)" by simp_all
    thus "root3 ((snd k - snd j) * (i + fst j)) * (y (i + fst j - fst j) * x (i + fst j - fst k)) = root3 ((snd k - snd j) * fst j) * (root3 ((snd k - snd j) * i) * (y i * x (i - (fst k - fst j))))"
    proof -
      have e: "root3 ((snd k - snd j) * (i + fst j)) = root3 ((snd k - snd j) * i) * root3 ((snd k - snd j) * fst j)" by (simp only: distrib_left root3_add)
      show ?thesis unfolding e \<open>i + fst j - fst j = i\<close> \<open>i + fst j - fst k = i - (fst k - fst j)\<close> by (simp only: mult_ac)
    qed
  qed
  finally show ?thesis unfolding sum_distrib_left .
qed

text \<open>The entries for $x=(s,1,1)$ and $y=(-s,1+s,1+s)$ with $s^2=2s+2$.\<close>

lemma entry_three:
  fixes \<sigma> :: complex and \<epsilon> \<delta> :: 3
  assumes s: "\<sigma> * \<sigma> = 2 * \<sigma> + 2"
  defines "x \<equiv> \<lambda>i :: 3. if i = 0 then \<sigma> else 1" and "y \<equiv> \<lambda>i :: 3. if i = 0 then - \<sigma> else 1 + \<sigma>"
  defines "A \<equiv> \<lambda>\<epsilon> \<delta>. \<Sum>i\<in>UNIV. root3 (\<epsilon> * i) * (y i * x (i - \<delta>))"
  shows "root3 (- (\<epsilon> * \<delta>)) * (A \<epsilon> \<delta> * A (- \<epsilon>) (- \<delta>)) = (if \<epsilon> = 0 \<and> \<delta> = 0 then 0 else if \<epsilon> = 0 \<or> \<delta> = 0 then 9 * (4 * \<sigma> + 3) else - (9 * (4 * \<sigma> + 3)))"
proof -
  note w = root3_cases(3)
  have A: "A 0 0 = 0" "A 0 1 = 3 * \<sigma> + 3" "A 0 2 = 3 * \<sigma> + 3" "A 1 0 = - (3 * \<sigma> + 3)" "A 2 0 = - (3 * \<sigma> + 3)"
    "A 1 1 = (2 * \<sigma> + 1) * (root3 1 - 1)" "A 2 2 = (2 * \<sigma> + 1) * (root3 1 - 1)"
    "A 1 2 = - ((2 * \<sigma> + 1) * (root3 1 + 2))" "A 2 1 = - ((2 * \<sigma> + 1) * (root3 1 + 2))"
    unfolding A_def sum_3 x_def y_def by (simp_all add: root3_cases(1,2,4-6), (algebra | (insert s w, algebra) | (insert s, algebra) | (insert w, algebra))+)
  define w\<^sub>1 where "w\<^sub>1 = root3 1"
  have w1: "w\<^sub>1 * w\<^sub>1 = - 1 - w\<^sub>1" using w unfolding w\<^sub>1_def .
  have P: "(3 * \<sigma> + 3) * (3 * \<sigma> + 3) = 9 * (4 * \<sigma> + 3)" using s by algebra
  have P1: "(- 1 - w\<^sub>1) * ((2 * \<sigma> + 1) * (w\<^sub>1 - 1) * ((2 * \<sigma> + 1) * (w\<^sub>1 - 1))) = - (9 * (4 * \<sigma> + 3))" using s w1 by algebra
  have P2: "w\<^sub>1 * ((2 * \<sigma> + 1) * (w\<^sub>1 + 2) * ((2 * \<sigma> + 1) * (w\<^sub>1 + 2))) = - (9 * (4 * \<sigma> + 3))" using s w1 by algebra
  have n: "- (0 :: 3) = 0" "- (1 :: 3) = 2" "- (2 :: 3) = 1" "(1 :: 3) * 1 = 1" "(1 :: 3) * 2 = 2" "(2 :: 3) * 1 = 2" "(2 :: 3) * 2 = 1"
    "(0 :: 3) * \<eta> = 0" "\<eta> * (0 :: 3) = 0" for \<eta> :: 3 by simp_all
  have f: "((1 :: 3) = 0) = False" "((2 :: 3) = 0) = False" "((0 :: 3) = 0) = True" by simp_all
  have "(\<epsilon> = 0 \<or> \<epsilon> = 1 \<or> \<epsilon> = 2) \<and> (\<delta> = 0 \<or> \<delta> = 1 \<or> \<delta> = 2)" using exhaust_3[of \<epsilon>] exhaust_3[of \<delta>] by auto
  thus ?thesis
    by (elim conjE disjE; simp only: n A root3_cases(1,2) f simp_thms if_True if_False minus_mult_minus mult_zero_left mult_zero_right mult_1_left P P1[unfolded w\<^sub>1_def] P2[unfolded w\<^sub>1_def])
qed

definition first_three :: "3 \<times> 3 \<Rightarrow> complex ^ 3" where
  "first_three = orbit_three (\<lambda>i. if i = 0 then of_real (1 - sqrt 3) else 1)"

definition second_three :: "3 \<times> 3 \<Rightarrow> complex ^ 3" where
  "second_three = orbit_three (\<lambda>i. if i = 0 then - of_real (1 - sqrt 3) else 1 + of_real (1 - sqrt 3))"

theorem real_conference_matrix_three:
  defines "r \<equiv> 1 / sqrt (27 * (7 - 4 * sqrt 3))"
  defines "R \<equiv> \<lambda>k. r *\<^sub>R outer (first_three k) (second_three k)"
  shows "depolarizing_map (- 1 / 3) X = (\<Sum>k\<in>UNIV. R k ** X ** adj (R k))"
    and "3 * trace (R j ** R k) = (if j = k then 0 else if fst j = fst k \<or> snd j = snd k then 1 else - 1)"
proof -
  let ?s = "1 - sqrt 3 :: real"
  have q: "sqrt 3 * sqrt 3 = (3 :: real)" by simp
  have "sqrt 3 < 7 / 4" by (rule real_less_lsqrt) (simp_all add: power2_eq_square)
  hence p: "0 < 7 - 4 * sqrt 3" by simp
  have rr: "r * r * (27 * (7 - 4 * sqrt 3)) = 1" using p unfolding r_def by simp
  show "3 * trace (R j ** R k) = (if j = k then 0 else if fst j = fst k \<or> snd j = snd k then 1 else - 1)"
  proof -
    let ?x = "\<lambda>i :: 3. if i = 0 then complex_of_real ?s else 1" and ?y = "\<lambda>i :: 3. if i = 0 then - complex_of_real ?s else 1 + of_real ?s"
    define A where "A \<epsilon> \<delta> = (\<Sum>i\<in>UNIV. root3 (\<epsilon> * i) * (?y i * ?x (i - \<delta>)))" for \<epsilon> \<delta>
    define \<epsilon> \<delta> where "\<epsilon> = snd k - snd j" and "\<delta> = fst k - fst j"
    have s: "complex_of_real ?s * of_real ?s = 2 * of_real ?s + 2"
    proof -
      have "?s * ?s = 2 * ?s + 2" using q by (simp add: algebra_simps)
      hence "complex_of_real (?s * ?s) = of_real (2 * ?s + 2)" by (rule arg_cong)
      thus ?thesis unfolding of_real_mult of_real_add of_real_numeral .
    qed
    have y: "cnj (?y i) = ?y i" for i by simp
    have I: "cinner (second_three j) (first_three k) = root3 (\<epsilon> * fst j) * A \<epsilon> \<delta>"
      "cinner (second_three k) (first_three j) = root3 (- \<epsilon> * fst k) * A (- \<epsilon>) (- \<delta>)"
      unfolding first_three_def second_three_def orbit_three_inner[OF y] A_def \<epsilon>_def \<delta>_def by simp_all
    have "root3 (\<epsilon> * fst j) * root3 (- \<epsilon> * fst k) = root3 (- (\<epsilon> * \<delta>))" unfolding root3_add[symmetric] \<delta>_def by (simp add: algebra_simps)
    hence "cinner (second_three j) (first_three k) * cinner (second_three k) (first_three j) = root3 (- (\<epsilon> * \<delta>)) * (A \<epsilon> \<delta> * A (- \<epsilon>) (- \<delta>))"
      unfolding I by (metis mult.assoc mult.left_commute)
    also have "\<dots> = (if \<epsilon> = 0 \<and> \<delta> = 0 then 0 else if \<epsilon> = 0 \<or> \<delta> = 0 then 9 * (4 * of_real ?s + 3) else - (9 * (4 * of_real ?s + 3)))"
      unfolding A_def by (rule entry_three[OF s])
    finally have e: "cinner (second_three j) (first_three k) * cinner (second_three k) (first_three j)
        = (if \<epsilon> = 0 \<and> \<delta> = 0 then 0 else if \<epsilon> = 0 \<or> \<delta> = 0 then 9 * (4 * of_real ?s + 3) else - (9 * (4 * of_real ?s + 3)))" .
    have "trace (R j ** R k) = of_real (r * r) * (cinner (second_three j) (first_three k) * cinner (second_three k) (first_three j))"
    proof -
      have "R j ** R k = (r * r) *\<^sub>R (outer (first_three j) (second_three j) ** outer (first_three k) (second_three k))"
        unfolding R_def by (simp add: vec_eq_iff matrix_matrix_mult_def sum_3 scaleR_conv_of_real[where 'a = complex] algebra_simps)
      moreover have "trace (c *\<^sub>R M) = of_real c * trace M" for c and M :: "complex ^ 3 ^ 3" by (simp add: trace_def sum_3 scaleR_conv_of_real[where 'a = complex] algebra_simps)
      ultimately show ?thesis by (simp only: trace_outer_outer)
    qed
    moreover have "3 * (complex_of_real (r * r) * (9 * (4 * of_real ?s + 3))) = of_real (r * r * (27 * (7 - 4 * sqrt 3)))" by (simp add: algebra_simps)
    hence "3 * (complex_of_real (r * r) * (9 * (4 * of_real ?s + 3))) = 1" unfolding rr by simp
    moreover have "j = k \<longleftrightarrow> \<epsilon> = 0 \<and> \<delta> = 0" "fst j = fst k \<or> snd j = snd k \<longleftrightarrow> \<epsilon> = 0 \<or> \<delta> = 0" unfolding \<epsilon>_def \<delta>_def by (auto simp: prod_eq_iff)
    ultimately show ?thesis unfolding e by (auto simp: algebra_simps)
  qed
  define N where "N = (?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2)"
  have poly: "((1 - h)\<^sup>2 + 2) * (3 * (1 - h)\<^sup>2 + 4 * (1 - h) + 2) = 24 * (7 - 4 * h)"
    "((1 - h)\<^sup>2 + 2) * (3 * (1 - h)\<^sup>2 + 4 * (1 - h) + 2) = - (8 * ((1 - (1 - h)) * (1 + (1 - h)) * (1 + 2 * (1 - h))))" if "h * h = 3" for h :: real
  proof -
    have e: "(1 - h)\<^sup>2 = 4 - 2 * h" using that by (simp add: power2_eq_square algebra_simps)
    have m: "h * (h * z) = 3 * z" for z using that by (metis mult.assoc)
    show "((1 - h)\<^sup>2 + 2) * (3 * (1 - h)\<^sup>2 + 4 * (1 - h) + 2) = 24 * (7 - 4 * h)" unfolding e by (simp add: algebra_simps that m)
    show "((1 - h)\<^sup>2 + 2) * (3 * (1 - h)\<^sup>2 + 4 * (1 - h) + 2) = - (8 * ((1 - (1 - h)) * (1 + (1 - h)) * (1 + 2 * (1 - h))))"
      unfolding e by (simp add: algebra_simps that m)
  qed
  have N: "N = 24 * (7 - 4 * sqrt 3)" unfolding N_def by (rule poly(1)[OF q])
  have s0: "- 1 / 3 * ((?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2)) = (3 + - 1 / 3) * ((1 - ?s) * (1 + ?s) * (1 + 2 * ?s))"
  proof -
    have "(?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2) = - (8 * ((1 - ?s) * (1 + ?s) * (1 + 2 * ?s)))" by (rule poly(2)[OF q])
    thus ?thesis by simp
  qed
  have t3: "3 + - 1 / 3 > (0 :: real)" by simp
  have c: "sqrt ((3 + - 1 / 3) / ((?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2))) * (1 / sqrt 3) = r"
  proof -
    have "(3 + - 1 / 3) / N * (1 / 3) = 1 / (27 * (7 - 4 * sqrt 3))" using p unfolding N by (simp add: field_simps)
    moreover have "1 / sqrt z = sqrt (1 / z)" for z :: real by (simp add: real_sqrt_divide)
    ultimately show ?thesis unfolding N_def[symmetric] r_def by (simp only: real_sqrt_mult[symmetric])
  qed
  have "outer (\<chi> i. root3 (b * i) * of_real (sqrt ((3 + - 1 / 3) / ((?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2))) * (if i - a = 0 then ?s else 1)))
      (\<chi> j. root3 (b * j) * of_real (if j - a = 0 then - ?s else 1 + ?s) * of_real (1 / sqrt 3)) = R (a, b)" (is "?L a b = _") for a b
  proof -
    have "?L a b = (sqrt ((3 + - 1 / 3) / ((?s\<^sup>2 + 2) * (3 * ?s\<^sup>2 + 4 * ?s + 2))) * (1 / sqrt 3)) *\<^sub>R outer (first_three (a, b)) (second_three (a, b))"
      unfolding first_three_def second_three_def orbit_three_def outer_def vec_eq_iff by (simp add: scaleR_conv_of_real[where 'a = complex] mult_ac)
    thus ?thesis unfolding c R_def .
  qed
  hence L: "(\<lambda>a b. ?L a b) = (\<lambda>a b. R (a, b))" by (intro ext)
  have "depolarizing_map (- 1 / 3) X = (\<Sum>(a, b)\<in>UNIV. (let M = ?L a b in M ** X ** adj M))" by (rule orbit_sum_three[OF s0 t3])
  also have "\<dots> = (\<Sum>k\<in>UNIV. R k ** X ** adj (R k))"
  proof (rule sum.cong[OF refl])
    fix k :: "3 \<times> 3"
    obtain a b where k: "k = (a, b)" by (rule prod.exhaust)
    show "(case k of (a, b) \<Rightarrow> let M = ?L a b in M ** X ** adj M) = R k ** X ** adj (R k)" unfolding k prod.case fun_cong[OF fun_cong[OF L]] Let_def ..
  qed
  finally show "depolarizing_map (- 1 / 3) X = (\<Sum>k\<in>UNIV. R k ** X ** adj (R k))" .
qed

end

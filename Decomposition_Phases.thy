theory Decomposition_Phases
  imports Rank_One_Relations
begin

section \<open>The third relation and the phases\<close>

subsection \<open>Inner products\<close>

lemma cinner_scale_left: "cinner (c *s x) y = cnj c * cinner x y"
  by (simp add: cinner_def sum_distrib_left mult_ac)

lemma cinner_scale_right: "cinner x (c *s y) = c * cinner x y"
  by (simp add: cinner_def sum_distrib_left mult_ac)

definition norm_sq :: "complex ^ 'd::finite \<Rightarrow> real" where
  "norm_sq x = (\<Sum>i\<in>UNIV. (cmod (x $ i))\<^sup>2)"

lemma cinner_self: "cinner x x = of_real (norm_sq x)"
  unfolding cinner_def norm_sq_def of_real_sum
  by (intro sum.cong refl) (simp only: complex_norm_square mult.commute)

lemma norm_sq_nonneg: "0 \<le> norm_sq x"
  by (simp add: norm_sq_def sum_nonneg)

lemma cinner_mult_flip: "cinner x y * cinner y x = of_real ((cmod (cinner x y))\<^sup>2)"
  unfolding complex_norm_square cinner_commute[of y x] complex_cnj_cnj ..

lemma cmod_cinner_commute: "cmod (cinner y x) = cmod (cinner x y)"
  unfolding cinner_commute[of x y] by simp

subsection \<open>Equality in the triangle inequality\<close>

lemma equal_terms:
  fixes z :: "'n::finite \<Rightarrow> complex"
  assumes S: "(\<Sum>l\<in>UNIV. z l) = S" and n: "\<And>l. cmod (z l) = cmod S / CARD('n)"
  shows "z l = S / CARD('n)"
proof -
  let ?n = "real CARD('n)"
  have n0: "?n > 0" by simp
  have e: "(cmod (z l - S / of_real ?n))\<^sup>2 = 2 * (cmod S)\<^sup>2 / ?n\<^sup>2 - 2 / ?n * Re (z l * cnj S)" for l
  proof -
    have "(cmod (z l - S / of_real ?n))\<^sup>2
        = (cmod (z l))\<^sup>2 + (cmod S)\<^sup>2 / ?n\<^sup>2 - 2 / ?n * Re (z l * cnj S)"
      unfolding cmod_power2 by (simp add: power2_diff power_divide add_divide_distrib algebra_simps)
    thus ?thesis unfolding n by (simp add: power_divide)
  qed
  have "(\<Sum>l\<in>UNIV. Re (z l * cnj S)) = Re (S * cnj S)"
    unfolding S[symmetric] sum_distrib_right[symmetric] Re_sum[symmetric] ..
  also have "\<dots> = (cmod S)\<^sup>2" by (simp only: complex_norm_square[symmetric] Re_complex_of_real)
  finally have r: "(\<Sum>l\<in>UNIV. Re (z l * cnj S)) = (cmod S)\<^sup>2" .
  have "(\<Sum>l\<in>UNIV. (cmod (z l - S / of_real ?n))\<^sup>2) = 0"
    unfolding e sum_subtractf sum_distrib_left[symmetric] r using n0
    by (simp add: field_simps power2_eq_square)
  hence "(cmod (z l - S / of_real ?n))\<^sup>2 = 0" by (subst (asm) sum_nonneg_eq_0_iff) auto
  thus ?thesis by simp
qed

subsection \<open>The relation from \<open>I + t \<omega>\<omega>*\<close>\<close>

lemma sum_pair: "(\<Sum>p\<in>UNIV. h p) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. h (i, j))"
  for h :: "'a::finite \<times> 'b::finite \<Rightarrow> complex"
  by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)

lemma sum_rotate: "(\<Sum>l\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. h l p q) = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. h l p q)"
  for h :: "'a::finite \<Rightarrow> 'b::finite \<Rightarrow> 'c::finite \<Rightarrow> complex"
proof -
  have "(\<Sum>l\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. h l p q) = (\<Sum>p\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>q\<in>UNIV. h l p q)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. h l p q)"
    by (intro sum.cong refl) (rule sum.swap)
  finally show ?thesis .
qed

lemma square_decompositionD:
  assumes "square_decomposition t x y"
  shows "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
       = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)"
  using assms unfolding square_decomposition_def by blast

lemma omega_relation:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t: "1 + t * real CARD('d) \<noteq> 0"
  shows "(1 + t * real CARD('d)) * (cinner (x m) (x m') * cinner (y m') (y m))
           = (if m = m' then 1 + t * real CARD('d) else 0) + of_real t * (cinner (x m) (y m) * cinner (y m') (x m'))"
proof -
  define e where "e = complex_of_real (1 + t * real CARD('d))"
  have e0: "e \<noteq> 0" using t unfolding e_def of_real_eq_0_iff .
  define f where "f p m = x m $ fst p * cnj (y m $ snd p)" for p m
  define g where "g m p = e * (cnj (x m $ fst p) * y m $ snd p)
      - (if fst p = snd p then of_real t * cinner (x m) (y m) else 0)" for m p
  note H = square_decompositionD[OF dec]
  have T: "(\<Sum>m\<in>UNIV. x m $ i * cnj (y m $ j) * cinner (x m) (y m)) = (if i = j then e else 0)" for i j
  proof -
    have "(\<Sum>m\<in>UNIV. x m $ i * cnj (y m $ j) * cinner (x m) (y m))
        = (\<Sum>k\<in>UNIV. \<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ k * cnj (y m $ j)))"
      unfolding cinner_def sum_distrib_left by (subst sum.swap) (simp only: mult_ac)
    also have "\<dots> = (\<Sum>k\<in>UNIV. (if k = i then (if i = j then 1 else 0) else 0) + (if i = j then of_real t else 0))"
      unfolding H by (intro sum.cong refl) auto
    also have "\<dots> = (if i = j then e else 0)" by (simp add: sum.distrib e_def)
    finally show ?thesis .
  qed
  have "(\<Sum>m\<in>UNIV. f p m * g m q) = (if p = q then e else 0)" for p q
  proof (cases p, cases q)
    fix i j k l assume p: "p = (i, j)" and q: "q = (k, l)"
    have "(\<Sum>m\<in>UNIV. f p m * g m q)
        = e * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ l * cnj (y m $ j)))
        - (if k = l then of_real t * (\<Sum>m\<in>UNIV. x m $ i * cnj (y m $ j) * cinner (x m) (y m)) else 0)"
      unfolding sum_distrib_left
      by (cases "k = l") (simp_all add: f_def g_def p q right_diff_distrib mult_ac flip: sum_subtractf)
    also have "\<dots> = (if p = q then e else 0)"
      unfolding H T p q by (auto simp: distrib_left)
    finally show ?thesis .
  qed
  from right_inverse_imp_left_inverse[OF this e0]
  have "(\<Sum>p\<in>UNIV. g m p * f p m') = (if m = m' then e else 0)" .
  moreover have "(\<Sum>p\<in>UNIV. g m p * f p m')
      = e * (cinner (x m) (x m') * cinner (y m') (y m)) - of_real t * (cinner (x m) (y m) * cinner (y m') (x m'))"
  proof -
    have "(\<Sum>p\<in>UNIV. g m p * f p m')
        = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. e * ((cnj (x m $ i) * x m' $ i) * (cnj (y m' $ j) * y m $ j)))
        - (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then of_real t * cinner (x m) (y m) * (x m' $ i * cnj (y m' $ j)) else 0)"
      unfolding sum_pair sum_subtractf[symmetric]
      by (intro sum.cong refl) (simp add: f_def g_def left_diff_distrib right_diff_distrib mult_ac)
    also have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. e * ((cnj (x m $ i) * x m' $ i) * (cnj (y m' $ j) * y m $ j)))
        = e * (cinner (x m) (x m') * cinner (y m') (y m))"
      unfolding cinner_def sum_product by (simp only: sum_distrib_left)
    also have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then of_real t * cinner (x m) (y m) * (x m' $ i * cnj (y m' $ j)) else 0)
        = of_real t * (cinner (x m) (y m) * cinner (y m') (x m'))"
      unfolding cinner_def[of "y m'"] sum_distrib_left by (simp add: mult_ac)
    finally show ?thesis .
  qed
  ultimately have "e * (cinner (x m) (x m') * cinner (y m') (y m))
      = (if m = m' then e else 0) + of_real t * (cinner (x m) (y m) * cinner (y m') (x m'))"
    by (simp only: diff_eq_eq)
  thus ?thesis unfolding e_def by simp
qed

text \<open>Without a condition on $t$: the square of the Gram matrix of the vectors $x_k\otimes\bar y_k$.\<close>

lemma omega_gram_square:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y"
  shows "(\<Sum>l\<in>UNIV. (cinner (x j) (x l) * cinner (y l) (y j)) * (cinner (x l) (x k) * cinner (y k) (y l)))
      = cinner (x j) (x k) * cinner (y k) (y j) + of_real t * (cinner (x j) (y j) * cinner (y k) (x k))"
proof -
  define A where "A p = cnj (x j $ fst p) * y j $ snd p" for p
  define B where "B q = x k $ fst q * cnj (y k $ snd q)" for q
  define X where "X l p = x l $ fst p * cnj (y l $ snd p)" for l p
  have F: "cinner (x j) (x l) * cinner (y l) (y j) = (\<Sum>p\<in>UNIV. A p * X l p)" for l
    unfolding cinner_def sum_product sum_pair A_def X_def fst_conv snd_conv by (simp only: mult_ac)
  have F': "cinner (x l) (x k) * cinner (y k) (y l) = (\<Sum>q\<in>UNIV. B q * cnj (X l q))" for l
    unfolding cinner_def sum_product sum_pair B_def X_def fst_conv snd_conv complex_cnj_mult complex_cnj_cnj
    by (simp only: mult_ac)
  have H: "(\<Sum>l\<in>UNIV. X l p * cnj (X l q)) = (if q = p then 1 else 0)
      + of_real t * ((if fst p = snd p then 1 else 0) * (if fst q = snd q then 1 else 0))" for p q
  proof -
    have "(\<Sum>l\<in>UNIV. X l p * cnj (X l q))
        = (\<Sum>l\<in>UNIV. x l $ fst p * cnj (x l $ fst q) * (y l $ snd q * cnj (y l $ snd p)))"
      unfolding X_def complex_cnj_mult complex_cnj_cnj by (simp only: mult_ac)
    also note square_decompositionD[OF dec]
    finally show ?thesis
      by (cases "fst p = fst q"; cases "snd q = snd p"; cases "fst p = snd p"; cases "snd q = fst q")
        (simp_all add: prod_eq_iff)
  qed
  have "(\<Sum>l\<in>UNIV. (cinner (x j) (x l) * cinner (y l) (y j)) * (cinner (x l) (x k) * cinner (y k) (y l)))
      = (\<Sum>l\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. A p * B q * (X l p * cnj (X l q)))"
    unfolding F F' sum_product by (simp only: mult_ac)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. A p * B q * (\<Sum>l\<in>UNIV. X l p * cnj (X l q)))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (if q = p then A p * B q else 0)
      + of_real t * ((if fst p = snd p then A p else 0) * (if fst q = snd q then B q else 0)))"
    unfolding H by (intro sum.cong refl) (simp add: distrib_left)
  also have "\<dots> = (\<Sum>p\<in>UNIV. A p * B p)
      + of_real t * ((\<Sum>p\<in>UNIV. if fst p = snd p then A p else 0) * (\<Sum>q\<in>UNIV. if fst q = snd q then B q else 0))"
    unfolding sum.distrib sum_product by (simp add: sum_distrib_left)
  also have "(\<Sum>p\<in>UNIV. A p * B p) = cinner (x j) (x k) * cinner (y k) (y j)"
    unfolding cinner_def sum_product sum_pair A_def B_def fst_conv snd_conv by (simp only: mult_ac)
  also have "(\<Sum>p\<in>UNIV. if fst p = snd p then A p else 0) = cinner (x j) (y j)"
    unfolding cinner_def sum_pair A_def fst_conv snd_conv by simp
  also have "(\<Sum>q\<in>UNIV. if fst q = snd q then B q else 0) = cinner (y k) (x k)"
    unfolding cinner_def sum_pair B_def fst_conv snd_conv by (simp add: mult.commute)
  finally show ?thesis .
qed

end

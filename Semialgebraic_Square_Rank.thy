theory Semialgebraic_Square_Rank
  imports Semialgebraic_Sets Decomposition_Exists Rank_Bounds
begin

section \<open>The set of parameters with $d^2$ terms is semialgebraic\<close>

subsection \<open>Complex polynomial expressions in real variables\<close>

definition complex_polynomial :: "(('v \<Rightarrow> real) \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_polynomial f \<longleftrightarrow> (\<lambda>u. Re (f u)) \<in> polynomial_functions UNIV \<and> (\<lambda>u. Im (f u)) \<in> polynomial_functions UNIV"

lemma polynomial_functions_diff:
  assumes "f \<in> polynomial_functions V" "g \<in> polynomial_functions V"
  shows "(\<lambda>u. f u - g u) \<in> polynomial_functions V"
  using polynomial_functions.add[OF assms(1) polynomial_functions.mult[OF polynomial_functions.const[of "- 1"] assms(2)]] by simp

lemma complex_polynomial_mult: "complex_polynomial f \<Longrightarrow> complex_polynomial g \<Longrightarrow> complex_polynomial (\<lambda>u. f u * g u)"
  unfolding complex_polynomial_def times_complex.sel
  by (elim conjE, intro conjI polynomial_functions_diff polynomial_functions.add polynomial_functions.mult)

lemma complex_polynomial_diff: "complex_polynomial f \<Longrightarrow> complex_polynomial g \<Longrightarrow> complex_polynomial (\<lambda>u. f u - g u)"
  unfolding complex_polynomial_def minus_complex.sel by (elim conjE, intro conjI polynomial_functions_diff)

lemma complex_polynomial_cnj: "complex_polynomial f \<Longrightarrow> complex_polynomial (\<lambda>u. cnj (f u))"
  using polynomial_functions.mult[OF polynomial_functions.const[of "- 1"], of "\<lambda>u. Im (f u)" UNIV] unfolding complex_polynomial_def by simp

lemma complex_polynomial_sum: "(\<And>i. i \<in> I \<Longrightarrow> complex_polynomial (f i)) \<Longrightarrow> complex_polynomial (\<lambda>u. \<Sum>i\<in>I. f i u)"
  unfolding complex_polynomial_def Re_sum Im_sum by (intro conjI function_ring_sum[OF polynomial_functions_ring]) simp_all

lemma zero_set_determined_by_signs:
  fixes f :: "'i::finite \<Rightarrow> ('v \<Rightarrow> real) \<Rightarrow> complex"
  assumes "\<And>i. complex_polynomial (f i)"
  shows "determined_by_signs (polynomial_functions UNIV) {u. \<forall>i. f i u = 0}"
proof -
  let ?B = "range (\<lambda>i u. Re (f i u)) \<union> range (\<lambda>i u. Im (f i u))"
  have z: "a = 0 \<longleftrightarrow> b = 0" if "sgn a = sgn b" for a b :: real using that by (metis sgn_zero_iff)
  have "u \<in> {u. \<forall>i. f i u = 0} \<longleftrightarrow> w \<in> {u. \<forall>i. f i u = 0}" if s: "same_signs ?B u w" for u w
  proof -
    have r: "Re (f i u) = 0 \<longleftrightarrow> Re (f i w) = 0" for i by (rule z, rule bspec[OF s[unfolded same_signs_def], of "\<lambda>u. Re (f i u)"]) simp
    have m: "Im (f i u) = 0 \<longleftrightarrow> Im (f i w) = 0" for i by (rule z, rule bspec[OF s[unfolded same_signs_def], of "\<lambda>u. Im (f i u)"]) simp
    show ?thesis unfolding mem_Collect_eq complex_eq_iff zero_complex.sel r m ..
  qed
  moreover have "?B \<subseteq> polynomial_functions UNIV" using assms unfolding complex_polynomial_def by blast
  ultimately show ?thesis unfolding determined_by_signs_def by (intro exI[of _ ?B]) simp
qed

subsection \<open>The real variables of a decomposition\<close>

text \<open>The variable \<open>None\<close> is $t$.  The variables \<open>Some (b, m, i, r)\<close> are the real and imaginary parts of the coordinates of the vectors $x_m$ and $y_m$.\<close>

definition coordinate :: "bool \<Rightarrow> 'm \<Rightarrow> 'd \<Rightarrow> ((bool \<times> 'm \<times> 'd \<times> bool) option \<Rightarrow> real) \<Rightarrow> complex" where
  "coordinate b m i u = Complex (u (Some (b, m, i, True))) (u (Some (b, m, i, False)))"

lemma complex_polynomial_coordinate: "complex_polynomial (coordinate b m i)"
  unfolding complex_polynomial_def coordinate_def by (simp add: polynomial_functions.var)

theorem square_decomposition_semialgebraic:
  "{t. \<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite. square_decomposition t x y} \<in> semialgebraic"
proof -
  define f :: "'d \<times> 'd \<times> 'd \<times> 'd \<Rightarrow> ((bool \<times> ('d \<times> 'd) \<times> 'd \<times> bool) option \<Rightarrow> real) \<Rightarrow> complex" where
    "f = (\<lambda>(i, j, k, l) u. (\<Sum>m\<in>UNIV. coordinate True m i u * cnj (coordinate True m k u) * (coordinate False m j u * cnj (coordinate False m l u)))
      - Complex ((if i = k \<and> j = l then 1 else 0) + u None * (if i = l \<and> j = k then 1 else 0)) 0)"
  have "complex_polynomial (\<lambda>u. Complex (a + u None * b) 0)" for a b and u :: "(bool \<times> ('d \<times> 'd) \<times> 'd \<times> bool) option \<Rightarrow> real"
    unfolding complex_polynomial_def complex.sel
    by (intro conjI polynomial_functions.add polynomial_functions.mult polynomial_functions.const polynomial_functions.var UNIV_I)
  note const = this
  have "complex_polynomial (f (i, j, k, l))" for i j k l unfolding f_def prod.case
    by (intro complex_polynomial_diff complex_polynomial_sum complex_polynomial_mult complex_polynomial_cnj complex_polynomial_coordinate const)
  hence "complex_polynomial (f e)" for e by (cases e) blast
  hence "{t. \<exists>u\<in>{u. \<forall>e. f e u = 0}. u None = t} \<in> semialgebraic" by (intro projection_semialgebraic zero_set_determined_by_signs)
  moreover have "(\<exists>u\<in>{u. \<forall>e. f e u = 0}. u None = t) \<longleftrightarrow> (\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y)" for t
  proof -
    have f0: "(\<forall>e. f e u = 0) \<longleftrightarrow> square_decomposition (u None) (\<lambda>m. \<chi> i. coordinate True m i u) (\<lambda>m. \<chi> i. coordinate False m i u)" for u
    proof -
      have c: "Complex ((if P then 1 else 0) + s * (if Q then 1 else 0)) 0 = (if P then 1 else 0) + of_real s * (if Q then 1 else 0)" for P Q s
        by (cases P; cases Q) (simp_all add: complex_eq_iff)
      show ?thesis unfolding square_decomposition_def f_def split_paired_All prod.case c vec_lambda_beta right_minus_eq ..
    qed
    show ?thesis
    proof
      assume "\<exists>u\<in>{u. \<forall>e. f e u = 0}. u None = t"
      then obtain u where "\<forall>e. f e u = 0" "u None = t" by blast
      thus "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y" unfolding f0 by blast
    next
      assume "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y"
      then obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where xy: "square_decomposition t x y" by blast
      define u where "u v = (case v of None \<Rightarrow> t | Some (b, m, i, r) \<Rightarrow> let c = (if b then x m else y m) $ i in if r then Re c else Im c)" for v
      have "(\<lambda>m. \<chi> i. coordinate True m i u) = x" "(\<lambda>m. \<chi> i. coordinate False m i u) = y" "u None = t"
        unfolding fun_eq_iff vec_eq_iff coordinate_def by (simp_all add: u_def)
      hence "\<forall>e. f e u = 0" unfolding f0 using xy by simp
      thus "\<exists>u\<in>{u. \<forall>e. f e u = 0}. u None = t" using \<open>u None = t\<close> by blast
    qed
  qed
  ultimately show ?thesis by simp
qed

lemma square_rank_iff_decomposition:
  assumes t: "- 1 / real CARD('d::finite) \<le> t" "t \<le> 1" and d: "2 \<le> CARD('d)"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)
    \<longleftrightarrow> (\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y)"
proof
  have t': "- 1 \<le> t * real CARD('d)" using t(1) by (simp add: field_simps)
  assume r: "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
  from entanglement_breaking_rank_attained[OF t' t(2)] obtain Rs :: "(complex ^ 'd ^ 'd) list"
    where "length Rs = CARD('d) * CARD('d)" "rank_one_kraus (depolarizing_map t) Rs" unfolding r by auto
  thus "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y" using square_decomposition_of_short_list[of t Rs] by auto
next
  assume "\<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y"
  then obtain x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where xy: "square_decomposition t x y" by blast
  obtain ms :: "('d \<times> 'd) list" where ms: "set ms = UNIV" "distinct ms" using finite_distinct_list[of "UNIV :: ('d \<times> 'd) set"] by auto
  define Rs where "Rs = map (\<lambda>m. outer (x m) (y m)) ms"
  have len: "length Rs = CARD('d) * CARD('d)" using distinct_card[OF ms(2)] ms(1) by (simp add: Rs_def)
  have "depolarizing_map t X = (\<Sum>A\<leftarrow>Rs. A ** X ** adj A)" for X
  proof (rule kraus_from_entries)
    fix i j k l
    have "(\<Sum>A\<leftarrow>Rs. A $ i $ j * cnj (A $ k $ l)) = (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ l * cnj (y m $ j)))"
      using sum_list_distinct_conv_sum_set[OF ms(2), of "\<lambda>m. outer (x m) (y m) $ i $ j * cnj (outer (x m) (y m) $ k $ l)"] ms(1)
      by (simp add: Rs_def o_def outer_def mult_ac)
    thus "(\<Sum>A\<leftarrow>Rs. A $ i $ j * cnj (A $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
      using xy unfolding square_decomposition_def by (simp add: eq_commute[of l])
  qed
  hence "rank_one_kraus (depolarizing_map t) Rs" unfolding rank_one_kraus_def by (auto simp: Rs_def)
  moreover have "0 < real CARD('d) + t"
  proof -
    have "- 1 \<le> - 1 / real CARD('d)" by (simp add: field_simps)
    thus ?thesis using t(1) d by linarith
  qed
  ultimately show "entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)"
    using entanglement_breaking_rank_square len by blast
qed

theorem square_rank_semialgebraic:
  assumes d: "2 \<le> CARD('d::finite)"
  shows "{t. - 1 / real CARD('d) \<le> t \<and> t \<le> 1 \<and> entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)} \<in> semialgebraic"
  (is "?E \<in> _")
proof -
  have "{t. a \<le> t} \<in> semialgebraic" "{t. t \<le> a} \<in> semialgebraic" for a :: real
  proof -
    have "- {t. 0 < poly [:a, - 1:] t} = {t. a \<le> t}" "- {t. 0 < poly [:- a, 1:] t} = {t. t \<le> a}" by auto
    thus "{t. a \<le> t} \<in> semialgebraic" "{t. t \<le> a} \<in> semialgebraic"
      using semialgebraic.complement[OF semialgebraic.positive[of "[:a, - 1:]"]] semialgebraic.complement[OF semialgebraic.positive[of "[:- a, 1:]"]] by simp_all
  qed
  hence "{t. - 1 / real CARD('d) \<le> t} \<inter> ({t. t \<le> 1} \<inter> {t. \<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y}) \<in> semialgebraic"
    by (intro semialgebraic_inter square_decomposition_semialgebraic)
  moreover have "?E = {t. - 1 / real CARD('d) \<le> t} \<inter> ({t. t \<le> 1} \<inter> {t. \<exists>x y :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. square_decomposition t x y})"
    using square_rank_iff_decomposition[where 'd = 'd, OF _ _ d] by blast
  ultimately show ?thesis by simp
qed

corollary square_rank_finite_intervals:
  assumes d: "2 \<le> CARD('d::finite)"
  shows "\<exists>J. finite J \<and> (\<forall>I\<in>J. is_interval I) \<and>
    {t. - 1 / real CARD('d) \<le> t \<and> t \<le> 1 \<and> entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) = CARD('d) * CARD('d)} = \<Union> J"
  by (rule semialgebraic_finite_intervals[OF square_rank_semialgebraic[OF d]])

text \<open>Near $0$, on each side, the rank is always $d^2$ or always larger.\<close>

corollary square_rank_near_zero:
  assumes d: "2 \<le> CARD('d::finite)"
  defines "r t \<equiv> entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
  shows "\<exists>\<epsilon>>0. ((\<forall>t\<in>{0<..<\<epsilon>}. r t = CARD('d) * CARD('d)) \<or> (\<forall>t\<in>{0<..<\<epsilon>}. CARD('d) * CARD('d) < r t))
    \<and> ((\<forall>t\<in>{- \<epsilon><..<0}. r t = CARD('d) * CARD('d)) \<or> (\<forall>t\<in>{- \<epsilon><..<0}. CARD('d) * CARD('d) < r t))"
proof -
  let ?E = "{t. - 1 / real CARD('d) \<le> t \<and> t \<le> 1 \<and> r t = CARD('d) * CARD('d)}"
  obtain e where e: "0 < e" "{0<..<0 + e} \<subseteq> ?E \<or> {0<..<0 + e} \<inter> ?E = {}" "{0 - e<..<0} \<subseteq> ?E \<or> {0 - e<..<0} \<inter> ?E = {}"
    using semialgebraic_near_point[OF square_rank_semialgebraic[OF d], of 0] unfolding r_def by blast
  define \<epsilon> where "\<epsilon> = min e (1 / real CARD('d))"
  have le: "\<epsilon> \<le> e" "\<epsilon> \<le> 1 / real CARD('d)" "0 < \<epsilon>" using e(1) by (simp_all add: \<epsilon>_def)
  have d1: "1 / real CARD('d) \<le> 1" by (simp add: field_simps)
  have rng: "- 1 / real CARD('d) \<le> t \<and> t \<le> 1" if "\<bar>t\<bar> < \<epsilon>" for t using that le d1 unfolding minus_divide_left by linarith
  have ge: "CARD('d) * CARD('d) \<le> r t" if "\<bar>t\<bar> < \<epsilon>" for t
  proof -
    have "- 1 \<le> t * real CARD('d)" using rng[OF that] by (simp add: field_simps)
    thus ?thesis unfolding r_def using square_le_rank[where 'd = 'd, of t] rng[OF that] d by blast
  qed
  have "(\<forall>t\<in>{0<..<\<epsilon>}. r t = CARD('d) * CARD('d)) \<or> (\<forall>t\<in>{0<..<\<epsilon>}. CARD('d) * CARD('d) < r t)"
  proof (cases "{0<..<0 + e} \<subseteq> ?E")
    case True thus ?thesis using le(1) by (intro disjI1 ballI) (auto dest!: subsetD)
  next
    case False
    hence n: "{0<..<0 + e} \<inter> ?E = {}" using e(2) by blast
    have "CARD('d) * CARD('d) < r t" if t: "t \<in> {0<..<\<epsilon>}" for t
    proof -
      have a: "\<bar>t\<bar> < \<epsilon>" and "t \<in> {0<..<0 + e}" using t le(1) by auto
      hence "r t \<noteq> CARD('d) * CARD('d)" using n rng[OF a] by blast
      thus ?thesis using ge[OF a] by simp
    qed
    thus ?thesis by blast
  qed
  moreover have "(\<forall>t\<in>{- \<epsilon><..<0}. r t = CARD('d) * CARD('d)) \<or> (\<forall>t\<in>{- \<epsilon><..<0}. CARD('d) * CARD('d) < r t)"
  proof (cases "{0 - e<..<0} \<subseteq> ?E")
    case True thus ?thesis using le(1) by (intro disjI1 ballI) (auto dest!: subsetD)
  next
    case False
    hence n: "{0 - e<..<0} \<inter> ?E = {}" using e(3) by blast
    have "CARD('d) * CARD('d) < r t" if t: "t \<in> {- \<epsilon><..<0}" for t
    proof -
      have a: "\<bar>t\<bar> < \<epsilon>" and "t \<in> {0 - e<..<0}" using t le(1) by auto
      hence "r t \<noteq> CARD('d) * CARD('d)" using n rng[OF a] by blast
      thus ?thesis using ge[OF a] by simp
    qed
    thus ?thesis by blast
  qed
  ultimately show ?thesis using le(3) by blast
qed

end

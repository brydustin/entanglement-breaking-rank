theory Decomposition_Exists
  imports Traceless_Frames
begin

section \<open>Every map $\Phi_t$ with $-\frac1d\le t\le1$ has a decomposition\<close>

text \<open>A list $L$ has the sums $S_{ijkl}=\sum_{R\in L}R_{ij}\overline{R_{kl}}$.  Scaling and concatenation of lists give all
nonnegative combinations.\<close>

definition entry_sums :: "(complex ^ 'd::finite ^ 'd) list \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex" where
  "entry_sums Rs i j k l = (\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l))"

definition rank_one_sums :: "('d::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex) \<Rightarrow> bool" where
  "rank_one_sums f \<longleftrightarrow> (\<exists>Rs :: (complex ^ 'd ^ 'd) list. (\<forall>R\<in>set Rs. \<exists>x y. R = outer x y) \<and> entry_sums Rs = f)"

lemma rank_one_sums_add: "rank_one_sums f \<Longrightarrow> rank_one_sums g \<Longrightarrow> rank_one_sums (\<lambda>i j k l. f i j k l + g i j k l)"
  unfolding rank_one_sums_def
proof (elim exE conjE)
  fix Rs Ss :: "(complex ^ 'a ^ 'a) list"
  assume "\<forall>R\<in>set Rs. \<exists>x y. R = outer x y" "entry_sums Rs = f" "\<forall>R\<in>set Ss. \<exists>x y. R = outer x y" "entry_sums Ss = g"
  thus "\<exists>Rs :: (complex ^ 'a ^ 'a) list. (\<forall>R\<in>set Rs. \<exists>x y. R = outer x y) \<and> entry_sums Rs = (\<lambda>i j k l. f i j k l + g i j k l)"
    by (intro exI[of _ "Rs @ Ss"]) (auto simp: entry_sums_def fun_eq_iff)
qed

lemma rank_one_sums_scale:
  assumes "rank_one_sums f" and r: "r \<ge> 0"
  shows "rank_one_sums (\<lambda>i j k l. of_real r * f i j k l)"
proof -
  obtain Rs :: "(complex ^ 'a ^ 'a) list" where Rs: "\<And>R. R \<in> set Rs \<Longrightarrow> \<exists>x y. R = outer x y" "entry_sums Rs = f" using assms(1) unfolding rank_one_sums_def by blast
  have s: "complex_of_real (sqrt r) * of_real (sqrt r) = of_real r" unfolding of_real_mult[symmetric] using r by simp
  have "entry_sums (map (\<lambda>R. sqrt r *\<^sub>R R) Ss) i j k l = of_real r * entry_sums Ss i j k l" for Ss :: "(complex ^ 'a ^ 'a) list" and i j k l
  proof (induction Ss)
    case (Cons R Ss)
    have "(sqrt r *\<^sub>R R) $ i $ j * cnj ((sqrt r *\<^sub>R R) $ k $ l) = of_real r * (R $ i $ j * cnj (R $ k $ l))"
      unfolding s[symmetric] by (simp add: scaleR_conv_of_real[of _ "_ :: complex"])
    thus ?case using Cons by (simp add: entry_sums_def distrib_left)
  qed (simp add: entry_sums_def)
  moreover have "\<exists>x y. M = outer x y" if M: "M \<in> set (map (\<lambda>R. sqrt r *\<^sub>R R) Rs)" for M
  proof -
    obtain R where R: "R \<in> set Rs" "M = sqrt r *\<^sub>R R" using M by auto
    obtain x y where "R = outer x y" using Rs(1)[OF R(1)] by blast
    hence "M = sqrt r *\<^sub>R outer x y" using R(2) by simp
    hence "M = outer (sqrt r *\<^sub>R x) y" by (simp add: outer_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
    thus ?thesis by blast
  qed
  ultimately show ?thesis unfolding rank_one_sums_def using Rs(2) by (intro exI[of _ "map (\<lambda>R. sqrt r *\<^sub>R R) Rs"]) (auto simp: fun_eq_iff)
qed

lemma rank_one_sums_finite:
  assumes "finite I"
  shows "rank_one_sums (\<lambda>i j k l. \<Sum>m\<in>I. x m $ i * cnj (y m $ j) * (cnj (x m $ k) * y m $ l))"
proof -
  obtain ms where ms: "set ms = I" "distinct ms" using finite_distinct_list[OF assms] by blast
  have "entry_sums (map (\<lambda>m. outer (x m) (y m)) ms) i j k l = (\<Sum>m\<leftarrow>ms. x m $ i * cnj (y m $ j) * (cnj (x m $ k) * y m $ l))" for i j k l
    unfolding entry_sums_def by (simp add: outer_def o_def)
  hence "entry_sums (map (\<lambda>m. outer (x m) (y m)) ms) = (\<lambda>i j k l. \<Sum>m\<in>I. x m $ i * cnj (y m $ j) * (cnj (x m $ k) * y m $ l))"
    unfolding sum_list_distinct_conv_sum_set[OF ms(2)] ms(1) by (simp only: fun_eq_iff) blast
  thus ?thesis unfolding rank_one_sums_def by (intro exI[of _ "map (\<lambda>m. outer (x m) (y m)) ms"]) auto
qed

lemma rank_one_sums_kraus:
  assumes "rank_one_sums (\<lambda>i j k l :: 'd::finite. (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0))"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. rank_one_kraus (depolarizing_map t) Rs"
proof -
  obtain Rs :: "(complex ^ 'd ^ 'd) list" where Rs: "\<forall>R\<in>set Rs. \<exists>x y. R = outer x y"
      "entry_sums Rs = (\<lambda>i j k l. (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0))"
    using assms unfolding rank_one_sums_def by blast
  have "depolarizing_map t X = (\<Sum>R\<leftarrow>Rs. R ** X ** adj R)" for X
    by (rule kraus_from_entries) (use Rs(2) in \<open>simp add: entry_sums_def fun_eq_iff\<close>)
  thus ?thesis unfolding rank_one_kraus_def using Rs(1) by blast
qed

text \<open>The matrices $e_ie_j^*$ with weights $a_{ij}\ge0$.\<close>

lemma rank_one_sums_units:
  assumes "\<And>i j. a i j \<ge> 0"
  shows "rank_one_sums (\<lambda>i j k l :: 'd::finite. if i = k \<and> j = l then of_real (a i j) else 0)"
proof -
  have s: "complex_of_real (sqrt (a i j)) * of_real (sqrt (a i j)) = of_real (a i j)" for i j unfolding of_real_mult[symmetric] using assms by simp
  let ?x = "\<lambda>m :: 'd \<times> 'd. \<chi> i. if i = fst m then complex_of_real (sqrt (a (fst m) (snd m))) else 0" and ?y = "\<lambda>m :: 'd \<times> 'd. \<chi> i. (if i = snd m then 1 else 0 :: complex)"
  have "(\<Sum>m\<in>UNIV. ?x m $ i * cnj (?y m $ j) * (cnj (?x m $ k) * ?y m $ l)) = (if i = k \<and> j = l then of_real (a i j) else 0)" for i j k l
  proof -
    have "?x m $ i * cnj (?y m $ j) * (cnj (?x m $ k) * ?y m $ l) = (if m = (i, j) then (if i = k \<and> j = l then of_real (a i j) else 0) else 0)" for m
      by (cases m) (auto simp: s)
    thus ?thesis by simp
  qed
  thus ?thesis using rank_one_sums_finite[of "UNIV :: ('d \<times> 'd) set" ?x ?y] by simp
qed

text \<open>Averages over the vectors with entries $\pm1,\pm i$.\<close>

definition quarter :: "4 \<Rightarrow> complex" where
  "quarter a = (if a = 1 then \<i> else if a = 2 then - 1 else if a = 3 then - \<i> else 1)"

lemma quarter_add: "quarter (a + b) = quarter a * quarter b"
proof -
  have "\<forall>a b. quarter (a + b) = quarter a * quarter b" unfolding forall_4 by (simp add: quarter_def)
  thus ?thesis by blast
qed

lemma quarter_unit: "quarter a * cnj (quarter a) = 1"
  by (simp add: quarter_def)

lemma phase_average:
  fixes i j k l :: "'d::finite"
  shows "(\<Sum>z\<in>(UNIV :: (4 ^ 'd) set). quarter (z $ i) * cnj (quarter (z $ j)) * (cnj (quarter (z $ k)) * quarter (z $ l)))
      = (if (i = j \<and> k = l) \<or> (i = k \<and> j = l) then of_nat CARD(4 ^ 'd) else 0)"
proof (cases "(i = j \<and> k = l) \<or> (i = k \<and> j = l)")
  case True
  have "quarter (z $ i) * cnj (quarter (z $ j)) * (cnj (quarter (z $ k)) * quarter (z $ l)) = 1" for z :: "4 ^ 'd"
  proof -
    have "quarter (z $ i) * cnj (quarter (z $ j)) * (cnj (quarter (z $ k)) * quarter (z $ l)) = quarter (z $ i) * cnj (quarter (z $ i)) * (quarter (z $ l) * cnj (quarter (z $ l)))"
      using True by (elim disjE conjE; hypsubst; simp only: mult_ac)
    thus ?thesis by (simp add: quarter_unit)
  qed
  thus ?thesis using True by simp
next
  case False
  let ?f = "\<lambda>z :: 4 ^ 'd. quarter (z $ i) * cnj (quarter (z $ j)) * (cnj (quarter (z $ k)) * quarter (z $ l))"
  let ?c = "\<lambda>a b. quarter (if a = b then 1 else 0)"
  have "\<exists>a. ?c i a * cnj (?c j a) * (cnj (?c k a) * ?c l a) \<noteq> 1"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence h: "?c i a * cnj (?c j a) * (cnj (?c k a) * ?c l a) = 1" for a by blast
    consider "i \<noteq> j" "i \<noteq> k" | "i = j" "k \<noteq> l" | "i = k" "i \<noteq> j" "j \<noteq> l" using False by blast
    thus False
    proof cases
      case 1
      thus False using h[of i] by (cases "l = i") (simp_all add: quarter_def complex_eq_iff)
    next
      case 2
      thus False using h[of k] by (cases "j = k") (simp_all add: quarter_def complex_eq_iff)
    next
      case 3
      thus False using h[of j] by (simp add: quarter_def complex_eq_iff)
    qed
  qed
  then obtain a where a: "?c i a * cnj (?c j a) * (cnj (?c k a) * ?c l a) \<noteq> 1" by blast
  define s :: "4 ^ 'd" where "s = (\<chi> b. if b = a then 1 else 0)"
  have "(\<Sum>z\<in>UNIV. ?f z) = (\<Sum>z\<in>UNIV. ?f (z + s))" by (rule sum.reindex_bij_witness[of _ "\<lambda>z. z + s" "\<lambda>z. z - s"]) simp_all
  also have "\<dots> = (\<Sum>z\<in>UNIV. ?c i a * cnj (?c j a) * (cnj (?c k a) * ?c l a) * ?f z)"
    by (intro sum.cong refl) (simp add: s_def quarter_add mult_ac)
  also have "\<dots> = ?c i a * cnj (?c j a) * (cnj (?c k a) * ?c l a) * (\<Sum>z\<in>UNIV. ?f z)" by (rule sum_distrib_left[symmetric])
  finally have "(\<Sum>z\<in>UNIV. ?f z) = 0" using a by (simp only: mult_cancel_right1) blast
  thus ?thesis using False by simp
qed

lemma phase_sums: "rank_one_sums (\<lambda>i j k l :: 'd::finite. if (i = j \<and> k = l) \<or> (i = k \<and> j = l) then 1 else 0)"
proof -
  let ?n = "real CARD(4 ^ 'd)"
  let ?x = "\<lambda>z :: 4 ^ 'd. \<chi> i. quarter (z $ i)"
  have "rank_one_sums (\<lambda>i j k l :: 'd. of_real (1 / ?n) * (\<Sum>z\<in>UNIV. ?x z $ i * cnj (?x z $ j) * (cnj (?x z $ k) * ?x z $ l)))"
    by (intro rank_one_sums_scale rank_one_sums_finite) simp_all
  moreover have "of_real (1 / ?n) * (\<Sum>z\<in>UNIV. ?x z $ i * cnj (?x z $ j) * (cnj (?x z $ k) * ?x z $ l)) = (if (i = j \<and> k = l) \<or> (i = k \<and> j = l) then 1 else 0)" for i j k l :: 'd
    unfolding vec_lambda_beta phase_average by simp
  ultimately show ?thesis by simp
qed

text \<open>For $t\ge0$ combine these vectors with matrices $e_ie_j^*$.\<close>

lemma decomposition_exists_nonneg:
  assumes t: "0 \<le> t" "t \<le> 1"
  shows "\<exists>Rs :: (complex ^ 'd::finite ^ 'd) list. rank_one_kraus (depolarizing_map t) Rs"
proof (rule rank_one_sums_kraus)
  have "rank_one_sums (\<lambda>i j k l :: 'd. of_real t * (if (i = j \<and> k = l) \<or> (i = k \<and> j = l) then 1 else 0) + (if i = k \<and> j = l then of_real (if i = j then 1 else 1 - t) else 0))"
    by (intro rank_one_sums_add rank_one_sums_scale phase_sums rank_one_sums_units) (use t in simp_all)
  moreover have "of_real t * (if (i = j \<and> k = l) \<or> (i = k \<and> j = l) then 1 else 0) + (if i = k \<and> j = l then of_real (if i = j then 1 else 1 - t) else 0)
      = (if i = k \<and> j = l then 1 else 0) + complex_of_real t * (if i = j \<and> k = l then 1 else 0)" for i j k l :: 'd
    by auto
  ultimately show "rank_one_sums (\<lambda>i j k l :: 'd. (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0))" by simp
qed

text \<open>For $t<0$ use the vectors $e_a+ze_b$ and $e_a-ze_b$ with $a\ne b$ and $z\in\{\pm1,\pm i\}$.\<close>

lemma quarter_average:
  "(\<Sum>c\<in>UNIV. (u1 + quarter c * v1) * cnj (cnj u2 - quarter c * cnj v2) * (cnj (cnj u3 + quarter c * cnj v3) * (u4 - quarter c * v4)))
     = 4 * ((u1 * u2 - v1 * v2) * (u3 * u4 - v3 * v4) + u1 * v2 * u3 * v4 + v1 * u2 * v3 * u4)"
  unfolding sum_4 quarter_def by (simp add: algebra_simps)

lemma pair_sums: "rank_one_sums (\<lambda>i j k l :: 'd::finite. (if i = k \<and> j = l then 1 else 0) - (if i = j \<and> k = l then 1 else 0)
    + (if i = j \<and> k = l \<and> i = k then of_real (real CARD('d) - 1) else 0))"
proof -
  let ?e = "\<lambda>a i :: 'd. if i = a then 1 else 0 :: complex"
  let ?x = "\<lambda>m :: ('d \<times> 'd) \<times> 4. \<chi> i. if fst (fst m) = snd (fst m) then 0 else ?e (fst (fst m)) i + quarter (snd m) * ?e (snd (fst m)) i"
  let ?y = "\<lambda>m :: ('d \<times> 'd) \<times> 4. \<chi> i. ?e (fst (fst m)) i - quarter (snd m) * ?e (snd (fst m)) i"
  define P where "P a b i j k l = (?e a i * ?e a j - ?e b i * ?e b j) * (?e a k * ?e a l - ?e b k * ?e b l) + ?e a i * ?e b j * ?e a k * ?e b l + ?e b i * ?e a j * ?e b k * ?e a l" for a b i j k l
  have "(\<Sum>m\<in>UNIV. ?x m $ i * cnj (?y m $ j) * (cnj (?x m $ k) * ?y m $ l))
      = 8 * ((if i = k \<and> j = l then 1 else 0) - (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then of_real (real CARD('d) - 1) else 0))" for i j k l
  proof -
    have "(\<Sum>m\<in>UNIV. ?x m $ i * cnj (?y m $ j) * (cnj (?x m $ k) * ?y m $ l))
        = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>c\<in>UNIV. ?x ((a, b), c) $ i * cnj (?y ((a, b), c) $ j) * (cnj (?x ((a, b), c) $ k) * ?y ((a, b), c) $ l))"
      unfolding sum_pair ..
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if a = b then 0 else 4 * P a b i j k l)"
    proof (intro sum.cong refl)
      fix a b
      show "(\<Sum>c\<in>UNIV. ?x ((a, b), c) $ i * cnj (?y ((a, b), c) $ j) * (cnj (?x ((a, b), c) $ k) * ?y ((a, b), c) $ l)) = (if a = b then 0 else 4 * P a b i j k l)"
      proof (cases "a = b")
        case False
        have "(\<Sum>c\<in>UNIV. ?x ((a, b), c) $ i * cnj (?y ((a, b), c) $ j) * (cnj (?x ((a, b), c) $ k) * ?y ((a, b), c) $ l))
            = (\<Sum>c\<in>UNIV. (?e a i + quarter c * ?e b i) * cnj (cnj (?e a j) - quarter c * cnj (?e b j)) * (cnj (cnj (?e a k) + quarter c * cnj (?e b k)) * (?e a l - quarter c * ?e b l)))"
          using False by (intro sum.cong refl) simp
        thus ?thesis unfolding quarter_average P_def using False by simp
      qed simp
    qed
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. 4 * P a b i j k l - (if a = b then 4 * P a a i j k l else 0))" by (intro sum.cong refl) simp
    also have "\<dots> = 4 * ((\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. P a b i j k l) - (\<Sum>a\<in>UNIV. P a a i j k l))"
      by (simp add: sum_subtractf sum_distrib_left right_diff_distrib)
    also have "(\<Sum>a\<in>UNIV. P a a i j k l) = (if i = j \<and> k = l \<and> i = k then 2 else 0)"
    proof -
      have "P a a i j k l = (if a = i then (if i = j \<and> k = l \<and> i = k then 2 else 0) else 0)" for a by (auto simp: P_def)
      thus ?thesis by simp
    qed
    also have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. P a b i j k l) = 2 * (if i = k \<and> j = l then 1 else 0) - 2 * (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then 2 * of_nat CARD('d) else 0)"
    proof -
      let ?I = "if i = j \<and> k = l \<and> i = k then 1 else 0 :: complex" and ?J = "if i = j \<and> k = l then 1 else 0 :: complex" and ?K = "if i = k \<and> j = l then 1 else 0 :: complex"
      have "P a b i j k l = (if a = i then ?I else 0) + (if b = i then ?I else 0) - (if b = k then (if a = i then ?J else 0) else 0) - (if b = i then (if a = k then ?J else 0) else 0)
          + (if b = j then (if a = i then ?K else 0) else 0) + (if b = i then (if a = j then ?K else 0) else 0)" for a b
        unfolding P_def by (auto simp: algebra_simps)
      thus ?thesis by (simp add: sum.distrib sum_subtractf if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)
    qed
    also have "4 * (2 * (if i = k \<and> j = l then 1 else 0) - 2 * (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then 2 * of_nat CARD('d) else 0) - (if i = j \<and> k = l \<and> i = k then 2 else 0))
        = 8 * ((if i = k \<and> j = l then 1 else 0) - (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then complex_of_real (real CARD('d) - 1) else 0))"
      by (cases "i = j"; cases "k = l"; cases "i = k"; cases "j = l") simp_all
    finally show ?thesis .
  qed
  note v = this
  have "rank_one_sums (\<lambda>i j k l :: 'd. of_real (1 / 8) * (\<Sum>m\<in>UNIV. ?x m $ i * cnj (?y m $ j) * (cnj (?x m $ k) * ?y m $ l)))"
    by (intro rank_one_sums_scale rank_one_sums_finite) simp_all
  moreover have "complex_of_real (1 / 8) * (8 * c) = c" for c by simp
  ultimately show ?thesis unfolding v by (simp only:)
qed

lemma decomposition_exists_nonpos:
  assumes t: "- 1 \<le> t * real CARD('d::finite)" "t \<le> 0"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. rank_one_kraus (depolarizing_map t) Rs"
proof (rule rank_one_sums_kraus)
  let ?D = "real CARD('d)"
  have "- t * 1 \<le> - t * ?D" using t(2) by (intro mult_left_mono) (simp_all add: Suc_leI)
  hence t1: "1 + t \<ge> 0" using t(1) by simp
  have "rank_one_sums (\<lambda>i j k l :: 'd. of_real (- t) * ((if i = k \<and> j = l then 1 else 0) - (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then of_real (?D - 1) else 0))
      + (if i = k \<and> j = l then of_real (if i = j then 1 + t * ?D else 1 + t) else 0))"
    by (intro rank_one_sums_add rank_one_sums_scale pair_sums rank_one_sums_units) (use t t1 in simp_all)
  moreover have "of_real (- t) * ((if i = k \<and> j = l then 1 else 0) - (if i = j \<and> k = l then 1 else 0) + (if i = j \<and> k = l \<and> i = k then of_real (?D - 1) else 0))
      + (if i = k \<and> j = l then of_real (if i = j then 1 + t * ?D else 1 + t) else 0)
      = (if i = k \<and> j = l then 1 else 0) + complex_of_real t * (if i = j \<and> k = l then 1 else 0)" for i j k l :: 'd
    by (auto simp: algebra_simps)
  ultimately show "rank_one_sums (\<lambda>i j k l :: 'd. (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0))" by simp
qed

theorem entanglement_breaking_rank_attained:
  assumes t: "- 1 \<le> t * real CARD('d::finite)" "t \<le> 1"
  shows "\<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = entanglement_breaking_rank (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  have "\<exists>n. \<exists>Rs :: (complex ^ 'd ^ 'd) list. length Rs = n \<and> rank_one_kraus (depolarizing_map t) Rs"
    using decomposition_exists_nonneg[of t] decomposition_exists_nonpos[OF t(1)] t(2) by (cases "0 \<le> t") auto
  thus ?thesis unfolding entanglement_breaking_rank_def by (rule LeastI_ex)
qed

end

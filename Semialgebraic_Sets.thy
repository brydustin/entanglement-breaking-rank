theory Semialgebraic_Sets
  imports Sign_Patterns
begin

section \<open>Projections of semialgebraic sets\<close>

subsection \<open>Polynomials with coefficients in a ring of functions\<close>

definition function_ring :: "('a \<Rightarrow> real) set \<Rightarrow> bool" where
  "function_ring A \<longleftrightarrow> (\<forall>c. (\<lambda>x. c) \<in> A) \<and> (\<forall>f\<in>A. \<forall>g\<in>A. (\<lambda>x. f x + g x) \<in> A \<and> (\<lambda>x. f x * g x) \<in> A)"

lemma function_ringD:
  assumes "function_ring A"
  shows "(\<lambda>x. c) \<in> A" "f \<in> A \<Longrightarrow> g \<in> A \<Longrightarrow> (\<lambda>x. f x + g x) \<in> A" "f \<in> A \<Longrightarrow> g \<in> A \<Longrightarrow> (\<lambda>x. f x * g x) \<in> A"
  using assms unfolding function_ring_def by blast+

lemma function_ring_sum:
  assumes A: "function_ring A" and "\<And>i. i \<in> I \<Longrightarrow> f i \<in> A"
  shows "(\<lambda>x. \<Sum>i\<in>I. f i x) \<in> A"
  using assms(2) by (induction I rule: infinite_finite_induct) (simp_all add: function_ringD[OF A])

text \<open>\<open>coefficients_in A n F\<close>: $F(x)$ is a polynomial of degree less than $n$ with coefficients in $A$.\<close>

definition coefficients_in :: "('a \<Rightarrow> real) set \<Rightarrow> nat \<Rightarrow> ('a \<Rightarrow> real poly) \<Rightarrow> bool" where
  "coefficients_in A n F \<longleftrightarrow> (\<forall>i. (\<lambda>x. coeff (F x) i) \<in> A) \<and> (\<forall>x i. n \<le> i \<longrightarrow> coeff (F x) i = 0)"

lemma coefficients_inD:
  assumes "coefficients_in A n F"
  shows "(\<lambda>x. coeff (F x) i) \<in> A" "n \<le> i \<Longrightarrow> coeff (F x) i = 0"
  using assms unfolding coefficients_in_def by blast+

definition truncated :: "nat \<Rightarrow> ('a \<Rightarrow> real poly) \<Rightarrow> 'a \<Rightarrow> real poly" where
  "truncated n F x = F x - monom (coeff (F x) (n - 1)) (n - 1)"

lemma coefficients_in_truncated:
  assumes A: "function_ring A" and F: "coefficients_in A n F" and n: "1 \<le> n"
  shows "coefficients_in A (n - 1) (truncated n F)"
  unfolding coefficients_in_def
proof (intro conjI allI impI)
  fix i
  have "(\<lambda>x. coeff (truncated n F x) i) = (if i = n - 1 then (\<lambda>x. 0) else (\<lambda>x. coeff (F x) i))" by (auto simp: truncated_def fun_eq_iff)
  thus "(\<lambda>x. coeff (truncated n F x) i) \<in> A" using coefficients_inD(1)[OF F, of i] function_ringD(1)[OF A, of 0] by simp
next
  fix x i assume "n - 1 \<le> i"
  thus "coeff (truncated n F x) i = 0" using coefficients_inD(2)[OF F, of i x] n by (cases "i = n - 1") (simp_all add: truncated_def)
qed

lemma coefficients_in_pderiv:
  assumes A: "function_ring A" and F: "coefficients_in A n F"
  shows "coefficients_in A (n - 1) (\<lambda>x. pderiv (F x))"
  unfolding coefficients_in_def coeff_pderiv
  using function_ringD(3)[OF A function_ringD(1)[OF A] coefficients_inD(1)[OF F]] coefficients_inD(2)[OF F] by auto

lemma pseudo_remainder:
  assumes A: "function_ring A" and G: "coefficients_in A m G" and m: "1 \<le> m"
  shows "coefficients_in A n F \<Longrightarrow> \<exists>R k. coefficients_in A (m - 1) R \<and>
    (\<forall>x t. poly (G x) t = 0 \<longrightarrow> (coeff (G x) (m - 1)) ^ (2 * k) * poly (F x) t = poly (R x) t)"
proof (induction n arbitrary: F)
  case 0
  hence "coefficients_in A (m - 1) F" unfolding coefficients_in_def by blast
  thus ?case by (intro exI[of _ F] exI[of _ 0]) simp
next
  case (Suc n)
  show ?case
  proof (cases "Suc n \<le> m - 1")
    case True
    hence "coefficients_in A (m - 1) F" using Suc.prems unfolding coefficients_in_def by auto
    thus ?thesis by (intro exI[of _ F] exI[of _ 0]) simp
  next
    case False
    define b where "b x = coeff (G x) (m - 1)" for x
    define a where "a x = coeff (F x) n" for x
    define F1 where "F1 x = smult (b x) (F x) - smult (a x) (monom 1 (n - (m - 1)) * G x)" for x
    have ab: "a \<in> A" "b \<in> A" unfolding a_def b_def using coefficients_inD(1)[OF Suc.prems] coefficients_inD(1)[OF G] by (simp_all add: eta_contract_eq)
    have c: "coeff (F1 x) i = b x * coeff (F x) i + (- 1) * (a x * (if i < n - (m - 1) then 0 else coeff (G x) (i - (n - (m - 1)))))" for x i
      by (simp add: F1_def coeff_monom_mult)
    have "coefficients_in A n F1"
      unfolding coefficients_in_def
    proof (intro conjI allI impI)
      fix i
      have "(\<lambda>x. if i < n - (m - 1) then 0 else coeff (G x) (i - (n - (m - 1)))) \<in> A"
        using coefficients_inD(1)[OF G] function_ringD(1)[OF A] by (cases "i < n - (m - 1)") simp_all
      thus "(\<lambda>x. coeff (F1 x) i) \<in> A" unfolding c
        by (intro function_ringD(2,3)[OF A] function_ringD(1)[OF A] ab coefficients_inD(1)[OF Suc.prems])
    next
      fix x i assume i: "n \<le> i"
      show "coeff (F1 x) i = 0"
      proof (cases "i = n")
        case True
        have "n - (n - (m - 1)) = m - 1" using False by simp
        thus ?thesis unfolding c True using False by (simp add: a_def b_def)
      next
        case False
        hence "coeff (F x) i = 0" "coeff (G x) (i - (n - (m - 1))) = 0"
          using coefficients_inD(2)[OF Suc.prems, of i x] coefficients_inD(2)[OF G, of "i - (n - (m - 1))" x] i \<open>\<not> Suc n \<le> m - 1\<close> by auto
        thus ?thesis unfolding c by simp
      qed
    qed
    from Suc.IH[OF this] obtain R k where R: "coefficients_in A (m - 1) R" "\<And>x t. poly (G x) t = 0 \<Longrightarrow> b x ^ (2 * k) * poly (F1 x) t = poly (R x) t"
      unfolding b_def by blast
    have "coefficients_in A (m - 1) (\<lambda>x. smult (b x) (R x))"
      unfolding coefficients_in_def coeff_smult using function_ringD(3)[OF A ab(2) coefficients_inD(1)[OF R(1)]] coefficients_inD(2)[OF R(1)] by auto
    moreover have "b x ^ (2 * Suc k) * poly (F x) t = poly (smult (b x) (R x)) t" if "poly (G x) t = 0" for x t
    proof -
      have "poly (F1 x) t = b x * poly (F x) t" using that by (simp add: F1_def)
      hence "b x ^ (2 * k) * (b x * poly (F x) t) = poly (R x) t" using R(2)[OF that] by simp
      thus ?thesis by (simp add: mult_ac)
    qed
    ultimately show ?thesis unfolding b_def by blast
  qed
qed

lemma pseudo_remainder_sign:
  assumes "b ^ (2 * k) * a = c" "b \<noteq> 0"
  shows "sgn a = sgn (c :: real)"
proof -
  have "0 < b ^ (2 * k)" using assms(2) by (simp add: power_mult)
  hence "sgn (b ^ (2 * k)) = 1" by (simp only: sgn_pos)
  thus ?thesis unfolding assms(1)[symmetric] sgn_mult by simp
qed

subsection \<open>The signs of finitely many coefficients determine the pattern\<close>

definition same_signs :: "('a \<Rightarrow> real) set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "same_signs B x y \<longleftrightarrow> (\<forall>f\<in>B. sgn (f x) = sgn (f y))"

definition same_pattern :: "('a \<Rightarrow> real poly) set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "same_pattern P x y \<longleftrightarrow> (\<exists>h. increasing_bijection h \<and> (\<forall>F\<in>P. \<forall>t. sgn (poly (F x) t) = sgn (poly (F y) (h t))))"

lemma pderiv_of_length:
  assumes F: "coefficients_in A n F" and n: "2 \<le> n" and c: "coeff (F x) (n - 1) \<noteq> 0"
  shows "pderiv (F x) \<noteq> 0"
proof
  assume "pderiv (F x) = 0"
  hence "coeff (pderiv (F x)) (n - 2) = 0" by simp
  moreover have "Suc (n - 2) = n - 1" using n by simp
  ultimately have "coeff (F x) (n - 1) = 0" using n unfolding coeff_pderiv by (auto simp del: of_nat_Suc)
  thus False using c by simp
qed

theorem signs_determine_pattern:
  assumes A: "function_ring A"
  shows "(\<forall>(n, F)\<in>set L. coefficients_in A n F) \<Longrightarrow> \<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> same_pattern (snd ` set L) x y)"
proof (induction "mset (map fst L)" arbitrary: L rule: less_induct)
  case (less L)
  have LA: "coefficients_in A n F" if "(n, F) \<in> set L" for n F using less.prems that by blast
  have "\<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> coeff (F x) (n - 1) = 0 \<longrightarrow> same_pattern (snd ` set L) x y)"
    if e: "(n, F) \<in> set L" "1 \<le> n" for n F
  proof -
    obtain L1 L2 where L: "L = L1 @ (n, F) # L2" using split_list[OF e(1)] by blast
    define L' where "L' = (n - 1, truncated n F) # L1 @ L2"
    have "mset (map fst L') < mset (map fst L)"
    proof -
      have "{#n - 1#} < {#n#}" using e(2) by simp
      hence "{#n - 1#} + (mset (map fst L1) + mset (map fst L2)) < {#n#} + (mset (map fst L1) + mset (map fst L2))" by (rule add_strict_right_mono)
      thus ?thesis by (simp add: L L'_def)
    qed
    moreover have "\<forall>(n, F)\<in>set L'. coefficients_in A n F" using LA coefficients_in_truncated[OF A LA[OF e(1)] e(2)] by (auto simp: L L'_def)
    ultimately have "\<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> same_pattern (snd ` set L') x y)" by (rule less.hyps)
    then obtain B where B: "finite B" "B \<subseteq> A" "\<And>x y. same_signs B x y \<Longrightarrow> same_pattern (snd ` set L') x y" by blast
    let ?B = "insert (\<lambda>x. coeff (F x) (n - 1)) B"
    have "same_pattern (snd ` set L) x y" if s: "same_signs ?B x y" and z: "coeff (F x) (n - 1) = 0" for x y
    proof -
      have "same_signs B x y" "sgn (coeff (F x) (n - 1)) = sgn (coeff (F y) (n - 1))" using s by (simp_all add: same_signs_def)
      hence "coeff (F y) (n - 1) = 0" "same_pattern (snd ` set L') x y" using z B(3) by (simp_all add: sgn_zero_iff)
      moreover from this have "truncated n F x = F x" "truncated n F y = F y" using z by (simp_all add: truncated_def)
      ultimately show ?thesis unfolding same_pattern_def L L'_def by auto
    qed
    thus ?thesis using B(1,2) coefficients_inD(1)[OF LA[OF e(1)]] by (intro exI[of _ ?B]) auto
  qed
  hence "\<forall>e\<in>{e\<in>set L. 1 \<le> fst e}. \<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> coeff (snd e x) (fst e - 1) = 0 \<longrightarrow> same_pattern (snd ` set L) x y)" by auto
  from bchoice[OF this] obtain C where C0: "\<forall>e\<in>{e\<in>set L. 1 \<le> fst e}. finite (C e) \<and> C e \<subseteq> A \<and> (\<forall>x y. same_signs (C e) x y \<longrightarrow> coeff (snd e x) (fst e - 1) = 0 \<longrightarrow> same_pattern (snd ` set L) x y)" by blast
  have C: "\<And>e. e \<in> set L \<Longrightarrow> 1 \<le> fst e \<Longrightarrow> finite (C e)" "\<And>e. e \<in> set L \<Longrightarrow> 1 \<le> fst e \<Longrightarrow> C e \<subseteq> A"
    "\<And>e x y. e \<in> set L \<Longrightarrow> 1 \<le> fst e \<Longrightarrow> same_signs (C e) x y \<Longrightarrow> coeff (snd e x) (fst e - 1) = 0 \<Longrightarrow> same_pattern (snd ` set L) x y"
    using C0 by blast+
  define D where "D = (\<Union>e\<in>{e\<in>set L. 1 \<le> fst e}. C e) \<union> (\<lambda>e x. coeff (snd e x) (fst e - 1)) ` set L"
  have D: "finite D" unfolding D_def using C(1) by auto
  have "(\<Union>e\<in>{e\<in>set L. 1 \<le> fst e}. C e) \<subseteq> A" by (rule UN_least) (rule C(2), simp_all)
  moreover have "(\<lambda>e x. coeff (snd e x) (fst e - 1)) ` set L \<subseteq> A" using coefficients_inD(1)[OF LA] by auto
  ultimately have DA: "D \<subseteq> A" unfolding D_def by (rule Un_least)
  have "\<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs (B \<union> D) x y \<longrightarrow> (\<forall>e\<in>set L. 1 \<le> fst e \<longrightarrow> coeff (snd e x) (fst e - 1) \<noteq> 0 \<and> coeff (snd e y) (fst e - 1) \<noteq> 0) \<longrightarrow> same_pattern (snd ` set L) x y)"
  proof (cases "\<exists>e\<in>set L. 2 \<le> fst e")
    case False
    have "same_pattern (snd ` set L) x y" if s: "same_signs D x y" for x y
    proof -
      have "sgn (poly (F x) t) = sgn (poly (F y) t)" if F: "(n, F) \<in> set L" for n F t
      proof -
        have "n \<le> 1" using False F by force
        hence "coeff (F z) i = 0" if "0 < i" for z i using coefficients_inD(2)[OF LA[OF F], of i z] that by simp
        hence "degree (F z) = 0" for z by (metis degree_0 leading_coeff_0_iff neq0_conv)
        hence c: "poly (F z) t = coeff (F z) 0" for z t by (metis degree_0_id poly_const_conv coeff_pCons_0 degree_eq_zeroE)
        have "(\<lambda>x. coeff (F x) (n - 1)) \<in> D" unfolding D_def using F by (intro UnI2 image_eqI[of _ _ "(n, F)"]) simp_all
        from bspec[OF s[unfolded same_signs_def] this] have "sgn (coeff (F x) (n - 1)) = sgn (coeff (F y) (n - 1))" .
        thus ?thesis unfolding c using \<open>n \<le> 1\<close> by simp
      qed
      thus ?thesis unfolding same_pattern_def by (intro exI[of _ id]) (auto simp: increasing_bijection_def strict_mono_def)
    qed
    thus ?thesis by (intro exI[of _ "{}"]) simp
  next
    case True
    define n where "n = Max (fst ` set L)"
    have nL: "n \<in> fst ` set L" unfolding n_def using True by (intro Max_in) auto
    have nm: "m \<le> n" if "(m, G) \<in> set L" for m G unfolding n_def using that by (intro Max_ge) force+
    have n2: "2 \<le> n" using True nm by force
    obtain F where F: "(n, F) \<in> set L" using nL by auto
    obtain L1 L2 where L: "L = L1 @ (n, F) # L2" using split_list[OF F] by blast
    define Q where "Q = (n - 1, \<lambda>x. pderiv (F x)) # L1 @ L2"
    note FA = LA[OF F]
    have QA: "coefficients_in A m G" if "(m, G) \<in> set Q" for m G using that LA coefficients_in_pderiv[OF A FA] by (auto simp: Q_def L)
    have Qn: "m \<le> n" if "(m, G) \<in> set Q" for m G using that nm by (auto simp: Q_def L)
    have "\<forall>e. \<exists>R. e \<in> set Q \<and> 1 \<le> fst e \<longrightarrow> (\<exists>k. coefficients_in A (fst e - 1) R \<and>
        (\<forall>x t. poly (snd e x) t = 0 \<longrightarrow> (coeff (snd e x) (fst e - 1)) ^ (2 * k) * poly (F x) t = poly (R x) t))"
      using pseudo_remainder[OF A QA _ FA] by (metis prod.collapse)
    then obtain R where R: "\<And>e. e \<in> set Q \<Longrightarrow> 1 \<le> fst e \<Longrightarrow> \<exists>k. coefficients_in A (fst e - 1) (R e) \<and>
        (\<forall>x t. poly (snd e x) t = 0 \<longrightarrow> (coeff (snd e x) (fst e - 1)) ^ (2 * k) * poly (F x) t = poly (R e x) t)" by metis
    define L' where "L' = Q @ map (\<lambda>e. (fst e - 1, R e)) (filter (\<lambda>e. 1 \<le> fst e) Q)"
    have "mset (map fst L') < mset (map fst L)"
    proof -
      define N where "N = {#n - 1#} + mset (map (\<lambda>e. fst e - 1) (filter (\<lambda>e. 1 \<le> fst e) Q))"
      have "\<forall>m\<in>#N. m < n"
      proof
        fix m assume "m \<in># N"
        then consider "m = n - 1" | e where "e \<in> set Q" "1 \<le> fst e" "m = fst e - 1" by (auto simp: N_def)
        thus "m < n"
        proof cases
          case 1 thus ?thesis using n2 by simp
        next
          case 2 thus ?thesis using Qn[of "fst e" "snd e"] by simp
        qed
      qed
      hence "N < {#n#}" by (intro ex_gt_imp_less_multiset) auto
      hence "N + (mset (map fst L1) + mset (map fst L2)) < {#n#} + (mset (map fst L1) + mset (map fst L2))" by (rule add_strict_right_mono)
      moreover have "mset (map fst L') = N + (mset (map fst L1) + mset (map fst L2))" by (simp add: L'_def N_def Q_def o_def ac_simps)
      moreover have "mset (map fst L) = {#n#} + (mset (map fst L1) + mset (map fst L2))" by (simp add: L)
      ultimately show ?thesis by simp
    qed
    moreover have "\<forall>(n, F)\<in>set L'. coefficients_in A n F" using QA R unfolding L'_def by fastforce
    ultimately have "\<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> same_pattern (snd ` set L') x y)" by (rule less.hyps)
    then obtain B where B: "finite B" "B \<subseteq> A" "\<And>x y. same_signs B x y \<Longrightarrow> same_pattern (snd ` set L') x y" by blast
    have "same_pattern (snd ` set L) x y" if s: "same_signs (B \<union> D) x y"
      and lc: "\<forall>e\<in>set L. 1 \<le> fst e \<longrightarrow> coeff (snd e x) (fst e - 1) \<noteq> 0 \<and> coeff (snd e y) (fst e - 1) \<noteq> 0" for x y
    proof -
      have "same_signs B x y" using s unfolding same_signs_def by blast
      then obtain h where h: "increasing_bijection h" "\<And>G t. G \<in> snd ` set L' \<Longrightarrow> sgn (poly (G x) t) = sgn (poly (G y) (h t))"
        using B(3) unfolding same_pattern_def by blast
      have Fx: "pderiv (F x) \<noteq> 0" "pderiv (F y) \<noteq> 0" using pderiv_of_length[OF FA n2] lc F n2 by force+
      have hQ: "sgn (poly (snd e x) t) = sgn (poly (snd e y) (h t))" if "e \<in> set Q" for e t by (rule h(2)) (use that in \<open>simp add: L'_def\<close>)
      have lQ: "coeff (snd e z) (fst e - 1) \<noteq> 0" if e: "e \<in> set Q" "1 \<le> fst e" and z: "z = x \<or> z = y" for e z
      proof (cases "e = (n - 1, \<lambda>x. pderiv (F x))")
        case True
        have "Suc (n - 1 - 1) = n - 1" using n2 by simp
        moreover have "coeff (F z) (n - 1) \<noteq> 0" using lc F n2 z by force
        ultimately show ?thesis unfolding True fst_conv snd_conv coeff_pderiv by (simp del: of_nat_Suc)
      next
        case False
        hence "e \<in> set L" using e(1) by (auto simp: Q_def L)
        thus ?thesis using lc e(2) z by blast
      qed
      have root: "sgn (poly (F x) t) = sgn (poly (F y) (h t))" if e: "e \<in> set Q" "snd e x \<noteq> 0" "poly (snd e x) t = 0" for e t
      proof -
        have e1: "1 \<le> fst e"
        proof (rule ccontr)
          assume "\<not> 1 \<le> fst e"
          hence "coeff (snd e x) i = 0" for i using coefficients_inD(2)[OF QA[of "fst e" "snd e"], of i x] e(1) by simp
          thus False using e(2) by (simp add: poly_eq_iff)
        qed
        obtain k where k: "\<And>x t. poly (snd e x) t = 0 \<Longrightarrow> (coeff (snd e x) (fst e - 1)) ^ (2 * k) * poly (F x) t = poly (R e x) t" using R[OF e(1) e1] by blast
        have y0: "poly (snd e y) (h t) = 0" using hQ[OF e(1), of t] e(3) by (simp add: sgn_zero_iff)
        have "(fst e - 1, R e) \<in> set L'" unfolding L'_def set_append set_map set_filter using e(1) e1 by (intro UnI2 image_eqI[of _ _ e]) simp_all
        from imageI[OF this, of snd] have RL: "R e \<in> snd ` set L'" by simp
        have "sgn (poly (F x) t) = sgn (poly (R e x) t)" by (rule pseudo_remainder_sign[OF k[OF e(3)] lQ[OF e(1) e1]]) simp
        also have "\<dots> = sgn (poly (R e y) (h t))" by (rule h(2)[OF RL])
        also have "\<dots> = sgn (poly (F y) (h t))" by (rule pseudo_remainder_sign[OF k[OF y0] lQ[OF e(1) e1], symmetric]) simp
        finally show ?thesis .
      qed
      have d: "(n - 1, \<lambda>x. pderiv (F x)) \<in> set Q" by (simp add: Q_def)
      have "\<exists>k. increasing_bijection k \<and> (\<forall>t. sgn (poly (F x) t) = sgn (poly (F y) (k t))) \<and> (\<forall>e\<in>set Q. \<forall>t. sgn (poly (snd e x) t) = sgn (poly (snd e y) (k t)))"
      proof (rule pattern_step[OF h(1) finite_set Fx])
        show "sgn (poly (pderiv (F x)) t) = sgn (poly (pderiv (F y)) (h t))" for t using hQ[OF d, of t] by simp
        show "sgn (poly (snd e x) t) = sgn (poly (snd e y) (h t))" if "e \<in> set Q" for e t by (rule hQ[OF that])
        show "sgn (poly (F x) t) = sgn (poly (F y) (h t))" if "poly (pderiv (F x)) t = 0 \<or> (\<exists>e\<in>set Q. snd e x \<noteq> 0 \<and> poly (snd e x) t = 0)" for t
          using that root[OF d] root Fx(1) by auto
      qed
      thus ?thesis unfolding same_pattern_def by (auto simp: L Q_def)
    qed
    thus ?thesis using B(1,2) by blast
  qed
  then obtain B where B: "finite B" "B \<subseteq> A" "\<And>x y. same_signs (B \<union> D) x y \<Longrightarrow>
    (\<forall>e\<in>set L. 1 \<le> fst e \<longrightarrow> coeff (snd e x) (fst e - 1) \<noteq> 0 \<and> coeff (snd e y) (fst e - 1) \<noteq> 0) \<Longrightarrow> same_pattern (snd ` set L) x y" by blast
  have "same_pattern (snd ` set L) x y" if s: "same_signs (B \<union> D) x y" for x y
  proof (cases "\<exists>e\<in>set L. 1 \<le> fst e \<and> coeff (snd e x) (fst e - 1) = 0")
    case True
    then obtain e where e: "e \<in> set L" "1 \<le> fst e" "coeff (snd e x) (fst e - 1) = 0" by blast
    have "same_signs (C e) x y" using s e(1,2) unfolding same_signs_def D_def by blast
    thus ?thesis by (rule C(3)[OF e(1,2) _ e(3)])
  next
    case False
    have "sgn (coeff (snd e x) (fst e - 1)) = sgn (coeff (snd e y) (fst e - 1))" if e: "e \<in> set L" for e
    proof -
      have "(\<lambda>x. coeff (snd e x) (fst e - 1)) \<in> B \<union> D" unfolding D_def using e by (intro UnI2 image_eqI[of _ _ e]) simp_all
      from bspec[OF s[unfolded same_signs_def] this] show ?thesis .
    qed
    hence "coeff (snd e x) (fst e - 1) = 0 \<longleftrightarrow> coeff (snd e y) (fst e - 1) = 0" if "e \<in> set L" for e using that by (metis sgn_zero_iff)
    thus ?thesis using False by (intro B(3)[OF s]) blast
  qed
  thus ?case using B(1,2) D DA by (intro exI[of _ "B \<union> D"]) auto
qed

subsection \<open>Elimination of real variables\<close>

inductive_set polynomial_functions :: "'v set \<Rightarrow> (('v \<Rightarrow> real) \<Rightarrow> real) set" for V where
  const: "(\<lambda>x. c) \<in> polynomial_functions V"
| var: "v \<in> V \<Longrightarrow> (\<lambda>x. x v) \<in> polynomial_functions V"
| add: "f \<in> polynomial_functions V \<Longrightarrow> g \<in> polynomial_functions V \<Longrightarrow> (\<lambda>x. f x + g x) \<in> polynomial_functions V"
| mult: "f \<in> polynomial_functions V \<Longrightarrow> g \<in> polynomial_functions V \<Longrightarrow> (\<lambda>x. f x * g x) \<in> polynomial_functions V"

lemma polynomial_functions_ring: "function_ring (polynomial_functions V)"
  unfolding function_ring_def by (blast intro: polynomial_functions.intros)

text \<open>A set is determined by signs if membership depends only on the signs of finitely many functions of the ring.  These are the
finite unions of sets given by finitely many equations and inequalities.\<close>

definition determined_by_signs :: "('a \<Rightarrow> real) set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "determined_by_signs A S \<longleftrightarrow> (\<exists>B. finite B \<and> B \<subseteq> A \<and> (\<forall>x y. same_signs B x y \<longrightarrow> (x \<in> S \<longleftrightarrow> y \<in> S)))"

lemma separate_variable:
  assumes "f \<in> polynomial_functions (insert v V)"
  shows "\<exists>n F. coefficients_in (polynomial_functions V) n F \<and> (\<forall>x t. f (x(v := t)) = poly (F x) t)"
  using assms
proof (induction rule: polynomial_functions.induct)
  case (const c)
  have "coefficients_in (polynomial_functions V) 1 (\<lambda>x. [:c:])" unfolding coefficients_in_def
    by (auto simp: coeff_pCons split: nat.split intro: polynomial_functions.const)
  thus ?case by (intro exI[of _ 1] exI[of _ "\<lambda>x. [:c:]"]) simp
next
  case (var u)
  show ?case
  proof (cases "u = v")
    case True
    have "coefficients_in (polynomial_functions V) 2 (\<lambda>x. [:0, 1:])" unfolding coefficients_in_def
      by (auto simp: coeff_pCons split: nat.split intro: polynomial_functions.const)
    thus ?thesis using True by (intro exI[of _ 2] exI[of _ "\<lambda>x. [:0, 1:]"]) simp
  next
    case False
    have "(\<lambda>x. coeff [:x u:] i) \<in> polynomial_functions V" for i
      using var False by (cases i) (auto intro: polynomial_functions.var polynomial_functions.const)
    hence "coefficients_in (polynomial_functions V) 1 (\<lambda>x. [:x u:])" unfolding coefficients_in_def by (auto simp: coeff_pCons split: nat.split)
    thus ?thesis using False by (intro exI[of _ 1] exI[of _ "\<lambda>x. [:x u:]"]) simp
  qed
next
  case (add f g)
  then obtain n F m G where F: "coefficients_in (polynomial_functions V) n F" "\<And>x t. f (x(v := t)) = poly (F x) t"
    and G: "coefficients_in (polynomial_functions V) m G" "\<And>x t. g (x(v := t)) = poly (G x) t" by blast
  have "coefficients_in (polynomial_functions V) (max n m) (\<lambda>x. F x + G x)" unfolding coefficients_in_def coeff_add
    using polynomial_functions.add[OF coefficients_inD(1)[OF F(1)] coefficients_inD(1)[OF G(1)]] coefficients_inD(2)[OF F(1)] coefficients_inD(2)[OF G(1)] by auto
  thus ?case by (intro exI[of _ "max n m"] exI[of _ "\<lambda>x. F x + G x"]) (simp add: F(2) G(2) del: fun_upd_apply)
next
  case (mult f g)
  then obtain n F m G where F: "coefficients_in (polynomial_functions V) n F" "\<And>x t. f (x(v := t)) = poly (F x) t"
    and G: "coefficients_in (polynomial_functions V) m G" "\<And>x t. g (x(v := t)) = poly (G x) t" by blast
  have "coefficients_in (polynomial_functions V) (n + m) (\<lambda>x. F x * G x)" unfolding coefficients_in_def coeff_mult
  proof (intro conjI allI impI)
    show "(\<lambda>x. \<Sum>j\<le>i. coeff (F x) j * coeff (G x) (i - j)) \<in> polynomial_functions V" for i
      by (intro function_ring_sum[OF polynomial_functions_ring] polynomial_functions.mult coefficients_inD(1)[OF F(1)] coefficients_inD(1)[OF G(1)])
    fix x i assume i: "n + m \<le> i"
    have "coeff (F x) j * coeff (G x) (i - j) = 0" for j
      using coefficients_inD(2)[OF F(1), of j x] coefficients_inD(2)[OF G(1), of "i - j" x] i by (cases "n \<le> j") auto
    thus "(\<Sum>j\<le>i. coeff (F x) j * coeff (G x) (i - j)) = 0" by (intro sum.neutral ballI)
  qed
  thus ?case by (intro exI[of _ "n + m"] exI[of _ "\<lambda>x. F x * G x"]) (simp add: F(2) G(2) del: fun_upd_apply)
qed

theorem projection_one_variable:
  assumes S: "determined_by_signs (polynomial_functions (insert v V)) S"
  shows "determined_by_signs (polynomial_functions V) {x. \<exists>t. x(v := t) \<in> S}"
proof -
  obtain B where B: "finite B" "B \<subseteq> polynomial_functions (insert v V)" "\<And>x y. same_signs B x y \<Longrightarrow> x \<in> S \<longleftrightarrow> y \<in> S" using S unfolding determined_by_signs_def by blast
  have "\<forall>f\<in>B. \<exists>e. coefficients_in (polynomial_functions V) (fst e) (snd e) \<and> (\<forall>x t. f (x(v := t)) = poly (snd e x) t)"
    using separate_variable B(2) by (metis fst_conv snd_conv subsetD)
  from bchoice[OF this] obtain E where E: "\<And>f. f \<in> B \<Longrightarrow> coefficients_in (polynomial_functions V) (fst (E f)) (snd (E f))" "\<And>f x t. f \<in> B \<Longrightarrow> f (x(v := t)) = poly (snd (E f) x) t" by blast
  obtain L where L: "set L = E ` B" using finite_list[OF finite_imageI[OF B(1), of E]] by blast
  have "\<forall>(n, F)\<in>set L. coefficients_in (polynomial_functions V) n F" unfolding L by (auto dest: E(1))
  from signs_determine_pattern[OF polynomial_functions_ring this] obtain C where C: "finite C" "C \<subseteq> polynomial_functions V"
    "\<And>x y. same_signs C x y \<Longrightarrow> same_pattern (snd ` set L) x y" by blast
  have one: "\<exists>t. y(v := t) \<in> S" if s: "same_signs C x y" and t: "x(v := t) \<in> S" for x y t
  proof -
    obtain h where h: "\<And>G t. G \<in> snd ` set L \<Longrightarrow> sgn (poly (G x) t) = sgn (poly (G y) (h t))" using C(3)[OF s] unfolding same_pattern_def by blast
    have "sgn (f (x(v := t))) = sgn (f (y(v := h t)))" if f: "f \<in> B" for f unfolding E(2)[OF f] by (rule h) (use f L in auto)
    hence "same_signs B (x(v := t)) (y(v := h t))" unfolding same_signs_def by blast
    thus ?thesis using B(3) t by blast
  qed
  have "same_signs C y x" if "same_signs C x y" for x y using that unfolding same_signs_def by simp
  hence "\<forall>x y. same_signs C x y \<longrightarrow> (x \<in> {x. \<exists>t. x(v := t) \<in> S} \<longleftrightarrow> y \<in> {x. \<exists>t. x(v := t) \<in> S})" using one by blast
  thus ?thesis unfolding determined_by_signs_def using C(1,2) by blast
qed

theorem projection_many_variables:
  assumes "finite W"
  shows "determined_by_signs (polynomial_functions (W \<union> V)) S \<Longrightarrow> determined_by_signs (polynomial_functions V) {x. \<exists>y. (\<lambda>u. if u \<in> W then y u else x u) \<in> S}"
  using assms
proof (induction W arbitrary: S rule: finite_induct)
  case empty thus ?case by simp
next
  case (insert v W)
  have "determined_by_signs (polynomial_functions (insert v (W \<union> V))) S" using insert.prems by simp
  from insert.IH[OF projection_one_variable[OF this]]
  have "determined_by_signs (polynomial_functions V) {x. \<exists>y. (\<lambda>u. if u \<in> W then y u else x u) \<in> {x. \<exists>t. x(v := t) \<in> S}}" .
  moreover have "(\<exists>y. (\<lambda>u. if u \<in> W then y u else x u) \<in> {x. \<exists>t. x(v := t) \<in> S}) \<longleftrightarrow> (\<exists>y. (\<lambda>u. if u \<in> insert v W then y u else x u) \<in> S)" for x
  proof
    assume "\<exists>y. (\<lambda>u. if u \<in> W then y u else x u) \<in> {x. \<exists>t. x(v := t) \<in> S}"
    then obtain y t where "(\<lambda>u. if u \<in> W then y u else x u)(v := t) \<in> S" by blast
    moreover have "(\<lambda>u. if u \<in> W then y u else x u)(v := t) = (\<lambda>u. if u \<in> insert v W then (y(v := t)) u else x u)" by auto
    ultimately show "\<exists>y. (\<lambda>u. if u \<in> insert v W then y u else x u) \<in> S" by metis
  next
    assume "\<exists>y. (\<lambda>u. if u \<in> insert v W then y u else x u) \<in> S"
    then obtain y where "(\<lambda>u. if u \<in> insert v W then y u else x u) \<in> S" by blast
    moreover have "(\<lambda>u. if u \<in> insert v W then y u else x u) = (\<lambda>u. if u \<in> W then y u else x u)(v := y v)" by auto
    ultimately show "\<exists>y. (\<lambda>u. if u \<in> W then y u else x u) \<in> {x. \<exists>t. x(v := t) \<in> S}" by auto
  qed
  ultimately show ?case by simp
qed

subsection \<open>Semialgebraic subsets of the real line\<close>

inductive_set semialgebraic :: "real set set" where
  positive: "{t. 0 < poly p t} \<in> semialgebraic"
| complement: "S \<in> semialgebraic \<Longrightarrow> - S \<in> semialgebraic"
| union: "S \<in> semialgebraic \<Longrightarrow> T \<in> semialgebraic \<Longrightarrow> S \<union> T \<in> semialgebraic"

lemma semialgebraic_inter: "S \<in> semialgebraic \<Longrightarrow> T \<in> semialgebraic \<Longrightarrow> S \<inter> T \<in> semialgebraic"
  using semialgebraic.complement[OF semialgebraic.union[OF semialgebraic.complement semialgebraic.complement], of S T] by simp

lemma semialgebraic_empty: "{} \<in> semialgebraic"
  using semialgebraic.positive[of 0] by simp

lemma semialgebraic_sign: "{t. sgn (poly p t) = s} \<in> semialgebraic"
proof -
  have n: "{t. poly p t < 0} \<in> semialgebraic" using semialgebraic.positive[of "- p"] by simp
  have "{t. poly p t = 0} = - ({t. 0 < poly p t} \<union> {t. poly p t < 0})" by auto
  hence z: "{t. poly p t = 0} \<in> semialgebraic" using semialgebraic.complement[OF semialgebraic.union[OF semialgebraic.positive n]] by simp
  consider "s = 1" | "s = 0" | "s = - 1" | "s \<notin> {1, 0, - 1}" by blast
  thus ?thesis
  proof cases
    case 1
    hence "{t. sgn (poly p t) = s} = {t. 0 < poly p t}" by (auto simp: sgn_real_def split: if_splits)
    thus ?thesis using semialgebraic.positive by simp
  next
    case 2 thus ?thesis using z by (simp add: sgn_zero_iff)
  next
    case 3
    hence "{t. sgn (poly p t) = s} = {t. poly p t < 0}" by (auto simp: sgn_real_def split: if_splits)
    thus ?thesis using n by simp
  next
    case 4
    hence "{t. sgn (poly p t) = s} = {}" by (auto simp: sgn_real_def split: if_splits)
    thus ?thesis using semialgebraic_empty by simp
  qed
qed

lemma semialgebraic_finite_union: "finite I \<Longrightarrow> (\<And>i. i \<in> I \<Longrightarrow> F i \<in> semialgebraic) \<Longrightarrow> (\<Union>i\<in>I. F i) \<in> semialgebraic"
  by (induction I rule: finite_induct) (simp_all add: semialgebraic_empty semialgebraic.union)

lemma semialgebraic_finite_inter: "finite I \<Longrightarrow> (\<And>i. i \<in> I \<Longrightarrow> F i \<in> semialgebraic) \<Longrightarrow> (\<Inter>i\<in>I. F i) \<in> semialgebraic"
proof (induction I rule: finite_induct)
  case empty show ?case using semialgebraic.complement[OF semialgebraic_empty] by simp
qed (simp add: semialgebraic_inter)

text \<open>Semialgebraic sets are the sets that the signs of finitely many polynomials determine.\<close>

theorem semialgebraic_iff_signs:
  "S \<in> semialgebraic \<longleftrightarrow> (\<exists>P :: real poly set. finite P \<and> (\<forall>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)))"
proof
  assume "S \<in> semialgebraic"
  thus "\<exists>P :: real poly set. finite P \<and> (\<forall>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S))"
  proof (induction rule: semialgebraic.induct)
    case (positive p)
    have pos: "0 < a \<longleftrightarrow> 0 < b" if "sgn a = sgn b" for a b :: real using that by (cases "0 < a"; cases "0 < b") (auto simp: sgn_real_def split: if_splits)
    have w: "s \<in> {t. 0 < poly p t} \<longleftrightarrow> t \<in> {t. 0 < poly p t}" if "\<forall>q\<in>{p}. sgn (poly q s) = sgn (poly q t)" for s t
      unfolding mem_Collect_eq by (rule pos) (use that in simp)
    show ?case by (intro exI[of _ "{p}"] conjI finite.emptyI finite.insertI allI impI) (rule w)
  next
    case (complement S) thus ?case unfolding Compl_iff by blast
  next
    case (union S T)
    then obtain P Q where "finite P" "\<And>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<Longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)"
      "finite Q" "\<And>s t. (\<forall>p\<in>Q. sgn (poly p s) = sgn (poly p t)) \<Longrightarrow> (s \<in> T \<longleftrightarrow> t \<in> T)" by blast
    thus ?case by (intro exI[of _ "P \<union> Q"] conjI finite_UnI allI impI) (unfold ball_Un Un_iff, blast+)
  qed
next
  assume "\<exists>P :: real poly set. finite P \<and> (\<forall>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S))"
  then obtain P :: "real poly set" where P: "finite P" "\<And>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<Longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)" by blast
  define c where "c t = (\<lambda>p\<in>P. sgn (poly p t))" for t
  have "c ` S \<subseteq> (\<Pi>\<^sub>E p\<in>P. {1, 0, - 1})" by (auto simp: c_def sgn_real_def)
  hence fin: "finite (c ` S)" by (rule finite_subset) (simp add: finite_PiE P(1))
  have "S = (\<Union>s\<in>c ` S. \<Inter>p\<in>P. {t. sgn (poly p t) = s p})"
  proof
    show "S \<subseteq> (\<Union>s\<in>c ` S. \<Inter>p\<in>P. {t. sgn (poly p t) = s p})" by (auto simp: c_def)
    show "(\<Union>s\<in>c ` S. \<Inter>p\<in>P. {t. sgn (poly p t) = s p}) \<subseteq> S"
    proof
      fix t assume "t \<in> (\<Union>s\<in>c ` S. \<Inter>p\<in>P. {t. sgn (poly p t) = s p})"
      then obtain s where s: "s \<in> S" "\<And>p. p \<in> P \<Longrightarrow> sgn (poly p t) = c s p" by auto
      hence "\<forall>p\<in>P. sgn (poly p t) = sgn (poly p s)" by (simp add: c_def)
      thus "t \<in> S" using P(2)[of t s] s(1) by blast
    qed
  qed
  moreover have "(\<Union>s\<in>c ` S. \<Inter>p\<in>P. {t. sgn (poly p t) = s p}) \<in> semialgebraic"
    by (intro semialgebraic_finite_union[OF fin] semialgebraic_finite_inter[OF P(1)] semialgebraic_sign)
  ultimately show "S \<in> semialgebraic" by simp
qed

lemma semialgebraic_cells:
  assumes "S \<in> semialgebraic"
  shows "\<exists>Z. finite Z \<and> (\<forall>s t. same_side Z id s t \<longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S))"
proof -
  obtain P :: "real poly set" where P: "finite P" "\<And>s t. (\<forall>p\<in>P. sgn (poly p s) = sgn (poly p t)) \<Longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)"
    using assms unfolding semialgebraic_iff_signs by blast
  define Z where "Z = (\<Union>p\<in>P - {0}. {t. poly p t = 0})"
  have "s \<in> S \<longleftrightarrow> t \<in> S" if side: "same_side Z id s t" for s t
  proof (rule P(2), intro ballI)
    fix p assume p: "p \<in> P"
    show "sgn (poly p s) = sgn (poly p t)"
    proof (cases "s \<in> Z \<or> p = 0")
      case True
      have "s = t" if "s \<in> Z" using side that unfolding same_side_def id_def by (metis linorder_neqE_linordered_idom order_less_irrefl)
      thus ?thesis using True by auto
    next
      case False
      show ?thesis by (rule sign_in_gap[of p Z s, OF _ _ side]) (use p False in \<open>auto simp: Z_def same_side_def\<close>)
    qed
  qed
  moreover have "finite Z" unfolding Z_def using P(1) by (auto intro: poly_roots_finite)
  ultimately show ?thesis by blast
qed

theorem semialgebraic_finite_intervals:
  assumes "S \<in> semialgebraic"
  shows "\<exists>J. finite J \<and> (\<forall>I\<in>J. is_interval I) \<and> S = \<Union> J"
proof -
  obtain Z where Z: "finite Z" "\<And>s t. same_side Z id s t \<Longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)" using semialgebraic_cells[OF assms] by blast
  define C where "C t = {s. same_side Z id t s}" for t
  have "C ` S \<subseteq> (\<lambda>(L, U). {s. \<forall>z\<in>Z. (z \<in> L \<longleftrightarrow> z < s) \<and> (z \<in> U \<longleftrightarrow> s < z)}) ` (Pow Z \<times> Pow Z)"
  proof
    fix X assume "X \<in> C ` S"
    then obtain t where "X = C t" by blast
    thus "X \<in> (\<lambda>(L, U). {s. \<forall>z\<in>Z. (z \<in> L \<longleftrightarrow> z < s) \<and> (z \<in> U \<longleftrightarrow> s < z)}) ` (Pow Z \<times> Pow Z)"
      by (intro image_eqI[of _ _ "({z\<in>Z. z < t}, {z\<in>Z. t < z})"]) (auto simp: C_def same_side_def)
  qed
  hence "finite (C ` S)" by (rule finite_subset) (simp add: Z(1))
  moreover have "is_interval (C t)" for t unfolding is_interval_1
  proof (intro ballI allI impI)
    fix a b x assume "a \<in> C t" "b \<in> C t" "a \<le> x \<and> x \<le> b"
    hence h: "a \<in> C t" "b \<in> C t" "a \<le> x" "x \<le> b" by auto
    have "(z < t) = (z < x) \<and> (t < z) = (x < z)" if "z \<in> Z" for z
      using h that unfolding C_def same_side_def id_def mem_Collect_eq by (smt (verit))
    thus "x \<in> C t" unfolding C_def same_side_def by simp
  qed
  moreover have "S = \<Union> (C ` S)"
  proof
    show "S \<subseteq> \<Union> (C ` S)" by (auto simp: C_def same_side_def)
    show "\<Union> (C ` S) \<subseteq> S" using Z(2) by (auto simp: C_def)
  qed
  ultimately show ?thesis by (intro exI[of _ "C ` S"]) blast
qed

text \<open>On each side of a point, a semialgebraic set contains all nearby points or none.\<close>

corollary semialgebraic_near_point:
  assumes "S \<in> semialgebraic"
  shows "\<exists>\<epsilon>>0. ({a<..<a + \<epsilon>} \<subseteq> S \<or> {a<..<a + \<epsilon>} \<inter> S = {}) \<and> ({a - \<epsilon><..<a} \<subseteq> S \<or> {a - \<epsilon><..<a} \<inter> S = {})"
proof -
  obtain Z where Z: "finite Z" "\<And>s t. same_side Z id s t \<Longrightarrow> (s \<in> S \<longleftrightarrow> t \<in> S)" using semialgebraic_cells[OF assms] by blast
  have "\<exists>\<epsilon>>0. \<forall>z\<in>Z. z \<noteq> a \<longrightarrow> \<epsilon> \<le> dist a z" by (rule finite_set_avoid[OF Z(1)])
  then obtain \<epsilon> where e: "0 < \<epsilon>" "\<And>z. z \<in> Z \<Longrightarrow> z \<noteq> a \<Longrightarrow> \<epsilon> \<le> \<bar>a - z\<bar>" by (auto simp: dist_real_def)
  have sides: "(a < z \<longrightarrow> a + \<epsilon> \<le> z) \<and> (z < a \<longrightarrow> z \<le> a - \<epsilon>)" if "z \<in> Z" for z using e(2)[OF that] by (cases "z = a") auto
  have r: "s \<in> S \<longleftrightarrow> t \<in> S" if "s \<in> {a<..<a + \<epsilon>}" "t \<in> {a<..<a + \<epsilon>}" for s t
  proof (rule Z(2), unfold same_side_def id_def, intro ballI)
    fix z assume z: "z \<in> Z"
    show "(z < s \<longleftrightarrow> z < t) \<and> (s < z \<longleftrightarrow> t < z)" using sides[OF z] that by (cases "a < z") auto
  qed
  have l: "s \<in> S \<longleftrightarrow> t \<in> S" if "s \<in> {a - \<epsilon><..<a}" "t \<in> {a - \<epsilon><..<a}" for s t
  proof (rule Z(2), unfold same_side_def id_def, intro ballI)
    fix z assume z: "z \<in> Z"
    show "(z < s \<longleftrightarrow> z < t) \<and> (s < z \<longleftrightarrow> t < z)" using sides[OF z] that by (cases "z < a") auto
  qed
  show ?thesis using e(1) r l by blast
qed

lemma one_variable_polynomial: "f \<in> polynomial_functions {v} \<Longrightarrow> \<exists>p. \<forall>x. f x = poly p (x v)"
proof (induction rule: polynomial_functions.induct)
  case (const c) show ?case by (rule exI[of _ "[:c:]"]) simp
next
  case (var u) thus ?case by (intro exI[of _ "[:0, 1:]"]) simp
next
  case (add f g) thus ?case by (metis poly_add)
next
  case (mult f g) thus ?case by (metis poly_mult)
qed

text \<open>The theorem of Tarski and Seidenberg for projections to the real line.\<close>

theorem projection_semialgebraic:
  fixes v :: "'v::finite"
  assumes S: "determined_by_signs (polynomial_functions UNIV) S"
  shows "{t. \<exists>x\<in>S. x v = t} \<in> semialgebraic"
proof -
  define E where "E = {x. \<exists>y. (\<lambda>u. if u \<in> UNIV - {v} then y u else x u) \<in> S}"
  define T where "T = {t. \<exists>x\<in>S. x v = t}"
  have "determined_by_signs (polynomial_functions {v}) E" unfolding E_def
    by (rule projection_many_variables[where W = "UNIV - {v}" and V = "{v}"]) (simp, simp only: Un_Diff_cancel2 Un_UNIV_left S)
  then obtain B where B: "finite B" "B \<subseteq> polynomial_functions {v}" and sB: "\<And>x y. same_signs B x y \<Longrightarrow> x \<in> E \<longleftrightarrow> y \<in> E"
    unfolding determined_by_signs_def by blast
  have "\<forall>f\<in>B. \<exists>p. \<forall>x. f x = poly p (x v)" by (intro ballI one_variable_polynomial subsetD[OF B(2)])
  from bchoice[OF this] obtain P where P0: "\<forall>f\<in>B. \<forall>x. f x = poly (P f) (x v)" ..
  have P: "f x = poly (P f) (x v)" if "f \<in> B" for f x by (rule spec[OF bspec[OF P0 that]])
  have e: "t \<in> T \<longleftrightarrow> (\<lambda>u. t) \<in> E" for t
  proof
    assume "t \<in> T"
    then obtain x where x: "x \<in> S" "x v = t" unfolding T_def by blast
    have "(\<lambda>u. if u \<in> UNIV - {v} then x u else t) = x" using x(2) by auto
    thus "(\<lambda>u. t) \<in> E" unfolding E_def mem_Collect_eq using x(1) by (intro exI[of _ x]) simp
  next
    assume "(\<lambda>u. t) \<in> E"
    then obtain y where "(\<lambda>u. if u \<in> UNIV - {v} then y u else t) \<in> S" unfolding E_def by blast
    from bexI[OF _ this, of "\<lambda>x. x v = t"] show "t \<in> T" unfolding T_def by simp
  qed
  have "s \<in> T \<longleftrightarrow> t \<in> T" if h: "\<forall>p\<in>P ` B. sgn (poly p s) = sgn (poly p t)" for s t
  proof -
    have "sgn (f (\<lambda>u. s)) = sgn (f (\<lambda>u. t))" if "f \<in> B" for f
      using bspec[OF h imageI[OF that]] unfolding P[OF that, of "\<lambda>u. s"] P[OF that, of "\<lambda>u. t"] .
    thus ?thesis unfolding e by (intro sB) (simp add: same_signs_def)
  qed
  hence "T \<in> semialgebraic" unfolding semialgebraic_iff_signs using finite_imageI[OF B(1), of P] by blast
  thus ?thesis unfolding T_def .
qed

end

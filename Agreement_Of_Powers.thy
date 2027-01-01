theory Agreement_Of_Powers
  imports Classical_Channels Cycle_Channels
begin

section \<open>Channels that agree for many powers\<close>

text \<open>A relation on a finite set of symbols is carried over to the type of indices.\<close>

lemma relpowp_transport:
  assumes h: "bij_betw h UNIV V" and c: "\<And>x z. x \<in> V \<Longrightarrow> E x z \<Longrightarrow> z \<in> V"
  shows "((\<lambda>x y. E (h x) (h y)) ^^ k) x y \<longleftrightarrow> (E ^^ k) (h x) (h y)"
proof (induction k arbitrary: x)
  case 0 show ?case using h by (simp add: bij_betw_def inj_eq)
next
  case (Suc k)
  have hV: "h x \<in> V" for x using h by (auto simp: bij_betw_def)
  have "(\<exists>u. E (h x) (h u) \<and> (E ^^ k) (h u) (h y)) \<longleftrightarrow> (\<exists>v. E (h x) v \<and> (E ^^ k) v (h y))"
    using c[OF hV] h unfolding bij_betw_def by (metis rangeE)
  thus ?case unfolding relpowp_Suc_first Suc .
qed

lemma relpowp_closed: "(E ^^ k) x z \<Longrightarrow> x \<in> V \<Longrightarrow> z \<in> V" if c: "\<And>x z. x \<in> V \<Longrightarrow> E x z \<Longrightarrow> z \<in> V"
proof (induction k arbitrary: z)
  case (Suc k) thus ?case unfolding relpowp_last using c by blast
qed simp

lemma common_output_transport:
  assumes h: "bij_betw h UNIV V" and c: "\<And>x z. x \<in> V \<Longrightarrow> E x z \<Longrightarrow> z \<in> V"
  shows "common_output (\<lambda>x y. E (h x) (h y)) k x y \<longleftrightarrow> common_output E k (h x) (h y)"
proof -
  have hV: "h x \<in> V" for x using h by (auto simp: bij_betw_def)
  have "(\<exists>z. (E ^^ k) (h x) (h z) \<and> (E ^^ k) (h y) (h z)) \<longleftrightarrow> (\<exists>w. (E ^^ k) (h x) w \<and> (E ^^ k) (h y) w)"
  proof -
    have "w \<in> V" if "(E ^^ k) (h x) w" for w by (rule relpowp_closed[OF _ that hV]) (rule c)
    thus ?thesis using h unfolding bij_betw_def by (metis rangeE)
  qed
  moreover have "((\<lambda>x y. E (h x) (h y)) ^^ k) x y \<longleftrightarrow> (E ^^ k) (h x) (h y)" for x y by (rule relpowp_transport[OF h]) (rule c)
  ultimately show ?thesis unfolding common_output_def by simp
qed

text \<open>Two relations on the symbols give two classical channels.\<close>

lemma channels_from_relations:
  fixes E F :: "symbol \<Rightarrow> symbol \<Rightarrow> bool"
  assumes V: "finite V" "card V = CARD('d::finite)"
    and E: "\<And>x z. x \<in> V \<Longrightarrow> E x z \<Longrightarrow> z \<in> V" "\<And>x. \<exists>z. E x z" and F: "\<And>x z. x \<in> V \<Longrightarrow> F x z \<Longrightarrow> z \<in> V" "\<And>x. \<exists>z. F x z"
    and agree: "\<And>k x y. Suc k \<le> n \<Longrightarrow> x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> common_output F (Suc k) x y \<longleftrightarrow> common_output E (Suc k) x y"
    and differ: "\<And>k. n < k \<Longrightarrow> \<exists>x\<in>V. \<exists>y\<in>V. common_output F k x y \<and> \<not> common_output E k x y"
  shows "\<exists>p q :: 'd \<Rightarrow> 'd \<Rightarrow> real. stochastic p \<and> stochastic q \<and>
    (\<forall>k\<le>n. power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
    (\<forall>k>n. power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k)"
proof -
  obtain h :: "'d \<Rightarrow> symbol" where h: "bij_betw h UNIV V" using finite_same_card_bij[of "UNIV :: 'd set" V] V by auto
  have hV: "h x \<in> V" for x using h by (auto simp: bij_betw_def)
  have sur: "\<exists>x. v = h x" if "v \<in> V" for v using h that by (auto simp: bij_betw_def)
  have "\<exists>y. E (h x) (h y)" "\<exists>y. F (h x) (h y)" for x using E F hV sur by metis+
  then obtain p q :: "'d \<Rightarrow> 'd \<Rightarrow> real" where p: "stochastic p" "support p = (\<lambda>x y. E (h x) (h y))" and q: "stochastic q" "support q = (\<lambda>x y. F (h x) (h y))"
    using stochastic_with_support[of "\<lambda>x y. E (h x) (h y)"] stochastic_with_support[of "\<lambda>x y. F (h x) (h y)"] by metis
  have tE: "common_output (\<lambda>x y. E (h x) (h y)) k x y \<longleftrightarrow> common_output E k (h x) (h y)" for k x y by (rule common_output_transport[OF h]) (rule E(1))
  have tF: "common_output (\<lambda>x y. F (h x) (h y)) k x y \<longleftrightarrow> common_output F k (h x) (h y)" for k x y by (rule common_output_transport[OF h]) (rule F(1))
  have sys: "power_system (classical_kraus p) k = power_system (classical_kraus q) k \<longleftrightarrow> (\<forall>x y. common_output E k (h x) (h y) = common_output F k (h x) (h y))" if "1 \<le> k" for k
    unfolding classical_systems_eq_iff[OF p(1) q(1) that] p(2) q(2) fun_eq_iff tE tF ..
  have "power_system (classical_kraus p) k = power_system (classical_kraus q) k" if "k \<le> n" for k
  proof (cases k)
    case (Suc j) thus ?thesis using sys[of k] agree[of j] that hV by simp
  qed simp
  moreover have "power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k" if k: "k > n" for k
  proof -
    obtain x y where "x \<in> V" "y \<in> V" "common_output F k x y" "\<not> common_output E k x y" using differ[OF k] by blast
    moreover have "1 \<le> k" using k by simp
    ultimately show ?thesis unfolding sys[OF \<open>1 \<le> k\<close>] using sur by metis
  qed
  ultimately show ?thesis using p(1) q(1) by blast
qed

theorem powers_agree_product:
  assumes ab: "a \<ge> 1" "b \<ge> 1" "coprime a b" and d: "CARD('d::finite) = a + b + 2"
  shows "\<exists>p q :: 'd \<Rightarrow> 'd \<Rightarrow> real. stochastic p \<and> stochastic q \<and>
    (\<forall>k\<le>a * b. power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
    (\<forall>k>a * b. power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k)"
proof -
  let ?J = "{j. 0 < j \<and> j < b}"
  have a: "a > 0" and b: "b > 0" and J: "?J \<subseteq> {..<b}" using ab by auto
  have c: "card (symbols a b True) = CARD('d)" unfolding card_symbols d by simp
  have m: "T \<in> symbols a b True" "Q (b - 1) \<in> symbols a b True" using b by (simp_all add: symbols_def)
  show ?thesis
  proof (rule channels_from_relations[OF finite_symbols c, where E = "arrow a b ?J True False" and F = "arrow a b ?J True True"])
    show "z \<in> symbols a b True" if "x \<in> symbols a b True" "arrow a b ?J True False x z" for x z by (rule arrow_symbols[OF a b J that])
    show "z \<in> symbols a b True" if "x \<in> symbols a b True" "arrow a b ?J True True x z" for x z by (rule arrow_symbols[OF a b J that])
    show "\<exists>z. arrow a b ?J True False x z" "\<exists>z. arrow a b ?J True True x z" for x by (rule arrow_total, simp)+
    show "common_output (arrow a b ?J True True) (Suc k) x y \<longleftrightarrow> common_output (arrow a b ?J True False) (Suc k) x y"
      if "Suc k \<le> a * b" "x \<in> symbols a b True" "y \<in> symbols a b True" for k x y by (rule first_construction_agrees[OF ab that])
    show "\<exists>x\<in>symbols a b True. \<exists>y\<in>symbols a b True. common_output (arrow a b ?J True True) k x y \<and> \<not> common_output (arrow a b ?J True False) k x y" if "a * b < k" for k
      by (intro bexI[OF _ m(1)] bexI[OF _ m(2)] conjI first_construction_differs[OF ab(1,2) that])
  qed
qed

theorem powers_agree_even:
  assumes ab: "a \<ge> 1" "a < b" "coprime a b" and d: "CARD('d::finite) = a + b + 1"
  shows "\<exists>p q :: 'd \<Rightarrow> 'd \<Rightarrow> real. stochastic p \<and> stochastic q \<and>
    (\<forall>k\<le>a * (b - 1). power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
    (\<forall>k>a * (b - 1). power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k)"
proof -
  let ?J = "{j. j < b \<and> j \<noteq> a}"
  have a: "a > 0" and b: "b > 0" and J: "?J \<subseteq> {..<b}" using ab by auto
  have "0 \<in> ?J" using ab by simp
  hence J0: "False \<or> ?J \<noteq> {}" by blast
  have c: "card (symbols a b False) = CARD('d)" unfolding card_symbols d by simp
  have m: "T \<in> symbols a b False" "Q (a - 1) \<in> symbols a b False" using ab by (simp_all add: symbols_def)
  show ?thesis
  proof (rule channels_from_relations[OF finite_symbols c, where E = "arrow a b ?J False False" and F = "arrow a b ?J False True"])
    show "z \<in> symbols a b False" if "x \<in> symbols a b False" "arrow a b ?J False False x z" for x z by (rule arrow_symbols[OF a b J that])
    show "z \<in> symbols a b False" if "x \<in> symbols a b False" "arrow a b ?J False True x z" for x z by (rule arrow_symbols[OF a b J that])
    show "\<exists>z. arrow a b ?J False False x z" "\<exists>z. arrow a b ?J False True x z" for x by (rule arrow_total[OF J0])+
    show "common_output (arrow a b ?J False True) (Suc k) x y \<longleftrightarrow> common_output (arrow a b ?J False False) (Suc k) x y"
      if "Suc k \<le> a * (b - 1)" "x \<in> symbols a b False" "y \<in> symbols a b False" for k x y by (rule second_construction_agrees[OF ab that])
    show "\<exists>x\<in>symbols a b False. \<exists>y\<in>symbols a b False. common_output (arrow a b ?J False True) k x y \<and> \<not> common_output (arrow a b ?J False False) k x y" if "a * (b - 1) < k" for k
      by (intro bexI[OF _ m(1)] bexI[OF _ m(2)] conjI second_construction_differs[OF ab(1,2) that])
  qed
qed

text \<open>In dimension $d\ge4$ the first $\lfloor(d-2)^2/4\rfloor$ systems do not determine the others.\<close>

corollary powers_lower_bound:
  assumes d: "CARD('d::finite) \<ge> 4"
  shows "\<exists>p q :: 'd \<Rightarrow> 'd \<Rightarrow> real. stochastic p \<and> stochastic q \<and>
    (\<forall>k\<le>(CARD('d) - 2)\<^sup>2 div 4. power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
    (\<forall>k>(CARD('d) - 2)\<^sup>2 div 4. power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k)"
proof (cases "even (CARD('d))")
  case True
  then obtain n where n: "CARD('d) = 2 * n" by blast
  define a where "a = n - 1"
  have a: "a \<ge> 1" "CARD('d) = a + Suc a + 1" using n d by (simp_all add: a_def)
  have "(CARD('d) - 2)\<^sup>2 = 4 * (a * (Suc a - 1))" unfolding a(2) by (simp add: power2_eq_square algebra_simps)
  hence "(CARD('d) - 2)\<^sup>2 div 4 = a * (Suc a - 1)" by simp
  thus ?thesis using powers_agree_even[OF a(1) lessI _ a(2)] by simp
next
  case False
  then obtain n where n: "CARD('d) = 2 * n + 1" using oddE by blast
  define a where "a = n - 1"
  have a: "a \<ge> 1" "CARD('d) = a + Suc a + 2" using n d by (simp_all add: a_def)
  have "(CARD('d) - 2)\<^sup>2 = 4 * (a * Suc a) + 1" unfolding a(2) by (simp add: power2_eq_square algebra_simps)
  hence "(CARD('d) - 2)\<^sup>2 div 4 = a * Suc a" by simp
  thus ?thesis using powers_agree_product[OF a(1) _ _ a(2)] by simp
qed

subsection \<open>An upper bound for classical channels\<close>

text \<open>The pairs with a common output form a symmetric relation, and each new system adds at least one pair of different symbols.\<close>

theorem classical_finite_test:
  fixes p q :: "'d::finite \<Rightarrow> 'd \<Rightarrow> real"
  assumes p: "stochastic p" and q: "stochastic q"
    and eq: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> CARD('d) * (CARD('d) - 1) div 2 \<Longrightarrow> power_system (classical_kraus p) k = power_system (classical_kraus q) k"
  shows "power_system (classical_kraus p) k = power_system (classical_kraus q) k"
proof (rule ccontr)
  assume "power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k"
  define E F where "E = support p" and "F = support q"
  define n where "n = (LEAST k. power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k)"
  have n: "power_system (classical_kraus p) n \<noteq> power_system (classical_kraus q) n" unfolding n_def by (rule LeastI) fact
  have less: "power_system (classical_kraus p) j = power_system (classical_kraus q) j" if "j < n" for j using not_less_Least that unfolding n_def by blast
  have "n \<noteq> 0" using n by (metis power_system.simps(1))
  then obtain m where m: "n = Suc m" using not0_implies_Suc by blast
  have mb: "CARD('d) * (CARD('d) - 1) div 2 < Suc m" using eq[of n] n m by (cases "n \<le> CARD('d) * (CARD('d) - 1) div 2") auto
  have same: "common_output E j = common_output F j" if "j \<le> m" for j
  proof (cases j)
    case 0 thus ?thesis by (simp add: fun_eq_iff)
  next
    case (Suc i)
    thus ?thesis using less[of j] classical_systems_eq_iff[OF p q, of j] that m unfolding E_def F_def by simp
  qed
  have diff: "common_output E (Suc m) \<noteq> common_output F (Suc m)" using n classical_systems_eq_iff[OF p q, of n] m unfolding E_def F_def by simp
  have tot: "\<exists>w. E z w" "\<exists>w. F z w" for z unfolding E_def F_def using support_total p q by blast+
  have mono: "common_output E j x y \<Longrightarrow> common_output E (Suc j) x y" "common_output F j x y \<Longrightarrow> common_output F (Suc j) x y" for j x y
    using common_output_step[of E] common_output_step[of F] tot by blast+
  define G where "G j = {(x, y). x \<noteq> y \<and> common_output E j x y}" for j
  have refl: "common_output E j x x" "common_output F j x x" for j x using mono by (induction j) simp_all
  have grow: "2 + card (G j) \<le> card (G (Suc j))" if j: "j < m" for j
  proof -
    have "common_output E j \<noteq> common_output E (Suc j)"
    proof
      assume e: "common_output E j = common_output E (Suc j)"
      hence e': "common_output F j = common_output F (Suc j)" using same[of j] same[of "Suc j"] j by simp
      have const: "common_output D (j + i) = common_output D j" if "common_output D j = common_output D (Suc j)" for D :: "'d \<Rightarrow> 'd \<Rightarrow> bool" and i
      proof (induction i)
        case (Suc i)
        have "common_output D (j + Suc i) = common_output D (Suc j)" unfolding add_Suc_right fun_eq_iff common_output_Suc Suc by simp
        thus ?case using that by simp
      qed simp
      have "Suc m = j + (Suc m - j)" using j by simp
      hence "common_output E (Suc m) = common_output E j" "common_output F (Suc m) = common_output F j" using const[OF e] const[OF e'] by metis+
      thus False using diff same[of j] j by simp
    qed
    then obtain x y where xy: "common_output E (Suc j) x y" "\<not> common_output E j x y" using mono(1)[of j] unfolding fun_eq_iff by blast
    have "x \<noteq> y" using xy(2) refl by blast
    have "{(x, y), (y, x)} \<union> G j \<subseteq> G (Suc j)" 
      using xy(1) common_output_sym[OF xy(1)] \<open>x \<noteq> y\<close> mono(1)[of j] by (auto simp: G_def)
    hence "card ({(x, y), (y, x)} \<union> G j) \<le> card (G (Suc j))" by (intro card_mono) simp_all
    moreover have "card ({(x, y), (y, x)} \<union> G j) = 2 + card (G j)"
      using xy(2) \<open>x \<noteq> y\<close> common_output_sym[of E j y x] by (subst card_Un_disjoint) (auto simp: G_def)
    ultimately show ?thesis by simp
  qed
  have size: "j \<le> m \<Longrightarrow> 2 * j \<le> card (G j)" for j
  proof (induction j)
    case (Suc j) thus ?case using grow[of j] by simp
  qed simp
  have full: "card {(x, y). x \<noteq> (y :: 'd)} = CARD('d) * (CARD('d) - 1)"
  proof -
    have "{(x, y). x \<noteq> (y :: 'd)} = (SIGMA x:UNIV. UNIV - {x})" by auto
    thus ?thesis by (simp add: card_Diff_subset)
  qed
  have "G m \<noteq> {(x, y). x \<noteq> y}"
  proof
    assume "G m = {(x, y). x \<noteq> y}"
    hence "common_output E m x y" for x y using refl(1) by (cases "x = y") (auto simp: G_def)
    hence "common_output E (Suc m) x y" "common_output F (Suc m) x y" for x y using mono same[of m] by simp_all
    thus False using diff by (simp add: fun_eq_iff)
  qed
  hence "G m \<subset> {(x, y). x \<noteq> y}" unfolding G_def by blast
  hence small: "card (G m) < CARD('d) * (CARD('d) - 1)" unfolding full[symmetric] by (intro psubset_card_mono) simp_all
  have "even (CARD('d) * (CARD('d) - 1))" by (cases "CARD('d)") simp_all
  then obtain c where c: "CARD('d) * (CARD('d) - 1) = 2 * c" by (elim evenE)
  have "c < Suc m" "card (G m) < 2 * c" using mb small unfolding c by simp_all
  thus False using size[of m] by simp
qed

end

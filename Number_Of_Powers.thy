theory Number_Of_Powers
  imports Small_Dimension_Pairs Agreement_Of_Powers Qubit_Classification Finite_Test Dimension_Four_Powers All_Channels
begin

section \<open>The number of powers that decide all later systems\<close>

text \<open>$n(d)$ is the least $n$ such that two channels on $M_d$ with $S_{\Phi_1^k}=S_{\Phi_2^k}$ for $1\le k\le n$ satisfy this for
all $k\ge1$. Every channel on $M_d$ has a list of $d^2$ Kraus operators, so these index the channels in the definition.\<close>

definition powers_decide :: "'d::finite itself \<Rightarrow> nat \<Rightarrow> bool" where
  "powers_decide ty n \<longleftrightarrow> (\<forall>(A :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd) (B :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd). channel A \<longrightarrow> channel B \<longrightarrow>
     (\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow> power_system A k = power_system B k) \<longrightarrow> (\<forall>k\<ge>1. power_system A k = power_system B k))"

definition number_of_powers :: "'d::finite itself \<Rightarrow> nat" where
  "number_of_powers ty = (LEAST n. powers_decide ty n)"

subsection \<open>Channels with $d^2$ Kraus operators\<close>

lemma matrix_add_rdistrib: "(A + B) ** C = A ** C + B ** C" for A B :: "complex ^ 'm::finite ^ 'n::finite"
  by (simp add: matrix_matrix_mult_def vec_eq_iff sum.distrib distrib_right)

lemma power_system_from_span:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes AB: "mspace.span (range A) \<subseteq> mspace.span (range B)"
  shows "power_system A k \<subseteq> power_system B k"
proof (induction k)
  case (Suc k)
  have "adj (A i) ** X ** A j \<in> power_system B (Suc k)" if X: "X \<in> power_system B k" for i j X
  proof -
    have A: "A m \<in> mspace.span (range B)" for m using AB mspace.span_base[of "A m" "range A"] by blast
    have 1: "adj (B m) ** X ** A j \<in> mspace.span (power_system B (Suc k))" for m
      by (rule map_into_span[where f = "\<lambda>Y. adj (B m) ** X ** Y" and g = "\<lambda>c. c", OF _ _ A])
        (auto simp: matrix_add_ldistrib mult_mscale intro: mspace.span_base power_system_sandwich X)
    have "adj (A i) ** X ** A j \<in> mspace.span (power_system B (Suc k))"
      by (rule map_into_span[where f = "\<lambda>Y. adj Y ** X ** A j" and g = cnj, OF _ _ A])
        (use 1 in \<open>auto simp: matrix_add_rdistrib mult_mscale adj_add\<close>)
    thus ?thesis using mspace.span_eq_iff[THEN iffD2, OF subspace_power_system] by blast
  qed
  hence "{adj (A i) ** X ** A j |i j X. X \<in> power_system A k} \<subseteq> power_system B (Suc k)" using Suc by blast
  thus ?case unfolding power_system.simps(2)[of A] by (intro mspace.span_minimal subspace_power_system)
qed simp

lemma square_kraus_list:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A"
  shows "\<exists>B :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. channel B \<and> (\<forall>k. power_system B k = power_system A k)"
proof -
  define C :: "complex ^ ('d \<times> 'd) ^ 'k" where "C = (\<chi> m p. A m $ fst p $ snd p)"
  have "positive_matrix (adj C ** C)" unfolding positive_matrix_def
  proof (intro conjI allI)
    show "adj (adj C ** C) = adj C ** C" by (simp add: adj_mult)
    fix v
    have "cinner v ((adj C ** C) *v v) = cinner (C *v v) (C *v v)" by (rule cinner_through_product[of v "\<lambda>_ :: unit. C" "()" "()" v])
    thus "0 \<le> Re (cinner v ((adj C ** C) *v v))" by (simp add: cinner_self norm_sq_nonneg)
  qed
  then obtain G :: "complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)" where G: "adj C ** C = adj G ** G" using positive_factorization by blast
  define B where "B r = (\<chi> i j. G $ r $ (i, j))" for r
  have e: "(\<Sum>m\<in>UNIV. cnj (A m $ i $ j) * A m $ k $ l) = (\<Sum>r\<in>UNIV. cnj (B r $ i $ j) * B r $ k $ l)" for i j k l
  proof -
    have "(adj C ** C) $ (i, j) $ (k, l) = (adj G ** G) $ (i, j) $ (k, l)" unfolding G ..
    thus ?thesis by (simp add: matrix_matrix_mult_def adj_def C_def B_def)
  qed
  have "(\<Sum>m\<in>UNIV. adj (A m) ** A m) = (\<Sum>r\<in>UNIV. adj (B r) ** B r)"
  proof -
    have "(\<Sum>m\<in>UNIV. (adj (A m) ** A m) $ j $ l) = (\<Sum>r\<in>UNIV. (adj (B r) ** B r) $ j $ l)" for j l
    proof -
      have "(\<Sum>m\<in>UNIV. (adj (A m) ** A m) $ j $ l) = (\<Sum>i\<in>UNIV. \<Sum>m\<in>UNIV. cnj (A m $ i $ j) * A m $ i $ l)"
        by (simp add: matrix_matrix_mult_def adj_def) (rule sum.swap)
      also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>m\<in>UNIV. cnj (B m $ i $ j) * B m $ i $ l)" unfolding e ..
      also have "\<dots> = (\<Sum>r\<in>UNIV. (adj (B r) ** B r) $ j $ l)" by (simp add: matrix_matrix_mult_def adj_def) (rule sum.swap)
      finally show ?thesis .
    qed
    thus ?thesis by (simp add: vec_eq_iff sum_matrix_entry)
  qed
  hence cB: "channel B" using ch unfolding channel_def by simp
  have sq: "of_real (\<Sum>m\<in>UNIV. (cmod (hs (D m) Z))\<^sup>2) = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. Z $ fst p $ snd p * cnj (Z $ fst q $ snd q) * (\<Sum>m\<in>UNIV. cnj (D m $ fst p $ snd p) * D m $ fst q $ snd q))"
    for D :: "'m::finite \<Rightarrow> complex ^ 'd ^ 'd" and Z
  proof -
    have h: "hs (D m) Z = (\<Sum>p\<in>UNIV. cnj (D m $ fst p $ snd p) * Z $ fst p $ snd p)" for m
      by (simp add: hs_def sum.cartesian_product UNIV_Times_UNIV[symmetric] case_prod_unfold del: UNIV_Times_UNIV)
    have "of_real ((cmod (hs (D m) Z))\<^sup>2) = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. Z $ fst p $ snd p * cnj (Z $ fst q $ snd q) * (cnj (D m $ fst p $ snd p) * D m $ fst q $ snd q))" for m
      unfolding complex_norm_square h cnj_sum sum_product by (simp add: mult_ac)
    hence "of_real (\<Sum>m\<in>UNIV. (cmod (hs (D m) Z))\<^sup>2) = (\<Sum>m\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. Z $ fst p $ snd p * cnj (Z $ fst q $ snd q) * (cnj (D m $ fst p $ snd p) * D m $ fst q $ snd q))" by simp
    also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>m\<in>UNIV. \<Sum>q\<in>UNIV. Z $ fst p $ snd p * cnj (Z $ fst q $ snd q) * (cnj (D m $ fst p $ snd p) * D m $ fst q $ snd q))" by (rule sum.swap)
    also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. \<Sum>m\<in>UNIV. Z $ fst p $ snd p * cnj (Z $ fst q $ snd q) * (cnj (D m $ fst p $ snd p) * D m $ fst q $ snd q))" by (intro sum.cong refl sum.swap)
    finally show ?thesis unfolding sum_distrib_left .
  qed
  have "complex_of_real (\<Sum>m\<in>UNIV. (cmod (hs (A m) Z))\<^sup>2) = of_real (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2)" for Z unfolding sq e ..
  hence s: "(\<Sum>m\<in>UNIV. (cmod (hs (A m) Z))\<^sup>2) = (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2)" for Z unfolding of_real_eq_iff .
  have "mspace.span (range A) \<subseteq> mspace.span (range B)" "mspace.span (range B) \<subseteq> mspace.span (range A)"
  proof -
    have one: "\<exists>c>0. \<forall>Z. (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> c * (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2)"
      by (intro exI[of _ "1 :: real"] conjI allI) (simp_all only: mult_1 order_refl zero_less_one)
    show "mspace.span (range A) \<subseteq> mspace.span (range B)" unfolding span_le_iff_dominated s by (rule one)
    show "mspace.span (range B) \<subseteq> mspace.span (range A)" unfolding span_le_iff_dominated s by (rule one)
  qed
  hence "power_system B k = power_system A k" for k by (intro equalityI power_system_from_span)
  with cB show ?thesis by blast
qed

subsection \<open>Upper and lower bounds\<close>

lemma powers_decide_iff:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes n: "powers_decide TYPE('d) n" and ch: "channel A" "channel B" and e: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> n \<Longrightarrow> power_system A k = power_system B k"
  shows "power_system A k = power_system B k"
proof (cases k)
  case (Suc j)
  obtain A' B' :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where "channel A'" "channel B'" and k: "\<And>k. power_system A' k = power_system A k" "\<And>k. power_system B' k = power_system B k"
    using square_kraus_list[OF ch(1)] square_kraus_list[OF ch(2)] by metis
  with n have "(\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow> power_system A k = power_system B k) \<longrightarrow> (\<forall>k\<ge>1. power_system A k = power_system B k)"
    unfolding powers_decide_def k[symmetric] by blast
  thus ?thesis using e Suc by simp
qed simp

lemma square_powers_decide: "powers_decide TYPE('d::finite) ((CARD('d))\<^sup>2 - 2)"
  unfolding powers_decide_def
proof (intro allI impI)
  fix A B :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" and k
  assume c: "channel A" "channel B" and e: "\<forall>k. 1 \<le> k \<and> k \<le> (CARD('d))\<^sup>2 - 2 \<longrightarrow> power_system A k = power_system B k"
  show "power_system A k = power_system B k" using e finite_test_for_powers[OF c, of k] by blast
qed

lemma number_of_powers_decides: "powers_decide TYPE('d::finite) (number_of_powers TYPE('d))"
  unfolding number_of_powers_def by (rule LeastI[of "powers_decide TYPE('d)", OF square_powers_decide])

lemma number_of_powers_le: "powers_decide TYPE('d::finite) n \<Longrightarrow> number_of_powers TYPE('d) \<le> n"
  unfolding number_of_powers_def by (rule Least_le)

lemma number_of_powers_gt:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes ch: "channel A" "channel B" and e: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> m \<Longrightarrow> power_system A k = power_system B k" and ne: "power_system A l \<noteq> power_system B l"
  shows "m < number_of_powers TYPE('d)"
proof (rule ccontr)
  assume "\<not> m < number_of_powers TYPE('d)"
  hence le: "number_of_powers TYPE('d) \<le> m" by (simp only: not_less)
  have "power_system A k = power_system B k" for k
  proof (rule powers_decide_iff[OF number_of_powers_decides ch])
    fix k assume "1 \<le> k" "k \<le> number_of_powers TYPE('d)"
    thus "power_system A k = power_system B k" using e order_trans[OF _ le] by blast
  qed
  with ne show False by blast
qed

theorem number_of_powers_bounds:
  assumes d: "4 \<le> CARD('d::finite)"
  shows "(CARD('d) - 2)\<^sup>2 div 4 + 1 \<le> number_of_powers TYPE('d)" "number_of_powers TYPE('d) \<le> (CARD('d))\<^sup>2 - 2"
proof -
  show "number_of_powers TYPE('d) \<le> (CARD('d))\<^sup>2 - 2" by (rule number_of_powers_le[OF square_powers_decide])
  obtain p q :: "'d \<Rightarrow> 'd \<Rightarrow> real" where p: "stochastic p" "stochastic q"
    and e: "\<And>k. k \<le> (CARD('d) - 2)\<^sup>2 div 4 \<Longrightarrow> power_system (classical_kraus p) k = power_system (classical_kraus q) k"
    and ne: "\<And>k. k > (CARD('d) - 2)\<^sup>2 div 4 \<Longrightarrow> power_system (classical_kraus p) k \<noteq> power_system (classical_kraus q) k"
    using powers_lower_bound[OF d] by blast
  have "(CARD('d) - 2)\<^sup>2 div 4 < number_of_powers TYPE('d)"
    by (rule number_of_powers_gt[OF classical_channel[OF p(1)] classical_channel[OF p(2)] e ne[OF lessI]])
  thus "(CARD('d) - 2)\<^sup>2 div 4 + 1 \<le> number_of_powers TYPE('d)" by simp
qed

subsection \<open>Two qubit channels with the same first system\<close>

text \<open>The completely dephasing channel, and the same channel followed by the Hadamard matrix.\<close>

definition dephasing_kraus :: "2 \<Rightarrow> complex ^ 2 ^ 2" where "dephasing_kraus i = unit_matrix (i, i)"

definition hadamard :: "complex ^ 2 ^ 2" where "hadamard = (\<chi> i j. of_real ((if i = 2 \<and> j = 2 then - 1 else 1) / sqrt 2))"

lemma hadamard_unitary: "adj hadamard ** hadamard = mat 1"
  by (simp add: vec_eq_iff forall_2 matrix_matrix_mult_def adj_def sum_2 hadamard_def mat_def of_real_mult[symmetric] flip: of_real_mult of_real_add)

lemma dephasing_channel: "channel dephasing_kraus" "channel (\<lambda>i. hadamard ** dephasing_kraus i)"
proof -
  have s: "(\<Sum>i\<in>UNIV. adj (dephasing_kraus i) ** dephasing_kraus i) = mat 1"
    unfolding dephasing_kraus_def adj_unit unit_mult mat_1_units by simp
  thus "channel dephasing_kraus" unfolding channel_def .
  have "adj (hadamard ** dephasing_kraus i) ** (hadamard ** dephasing_kraus i) = adj (dephasing_kraus i) ** (adj hadamard ** hadamard) ** dephasing_kraus i" for i
    by (simp add: adj_mult matrix_mul_assoc)
  thus "channel (\<lambda>i. hadamard ** dephasing_kraus i)" unfolding channel_def hadamard_unitary matrix_mul_rid using s by simp
qed

theorem dephasing_example:
  "power_system dephasing_kraus 1 = mspace.span (range (\<lambda>i. unit_matrix (i, i)))"
  "power_system (\<lambda>i. hadamard ** dephasing_kraus i) 1 = power_system dephasing_kraus 1"
  "1 \<le> k \<Longrightarrow> power_system dephasing_kraus k = power_system dephasing_kraus 1"
  "power_system (\<lambda>i. hadamard ** dephasing_kraus i) 2 = UNIV"
  "power_system dephasing_kraus 2 \<noteq> UNIV"
proof -
  let ?A = dephasing_kraus and ?B = "\<lambda>i. hadamard ** dephasing_kraus i"
  let ?D = "mspace.span (range (\<lambda>i :: 2. unit_matrix (i, i)))"
  have E: "adj (?A i) ** ?A j = (if i = j then unit_matrix (i, i) else 0)" for i j unfolding dephasing_kraus_def adj_unit unit_mult by simp
  have B: "adj (?B i) ** X ** ?B j = adj (?A i) ** (adj hadamard ** X ** hadamard) ** ?A j" for i j X by (simp add: adj_mult matrix_mul_assoc)
  have one: "power_system C 1 = mspace.span (range (\<lambda>(i, j). adj (C i) ** C j))" for C :: "2 \<Rightarrow> complex ^ 2 ^ 2"
  proof -
    have "operator_system C = power_system C 1" by (rule operator_system_power) simp
    thus ?thesis unfolding operator_system_def products_def[abs_def] by (simp add: case_prod_unfold)
  qed
  have "range (\<lambda>(i, j). adj (?A i) ** ?A j) \<subseteq> ?D" unfolding E by (auto intro: mspace.span_zero mspace.span_base[OF rangeI])
  moreover have "range (\<lambda>i. unit_matrix (i, i)) \<subseteq> range (\<lambda>(i, j). adj (?A i) ** ?A j)" unfolding E by (force simp: image_iff)
  ultimately show 1: "power_system ?A 1 = ?D" unfolding one by (intro antisym mspace.span_minimal mspace.subspace_span mspace.span_mono)
  have "adj (?B i) ** ?B j = adj (?A i) ** ?A j" for i j using B[of i "mat 1" j] by (simp add: hadamard_unitary)
  thus 2: "power_system ?B 1 = power_system ?A 1" unfolding one by simp
  have step: "power_system ?A (Suc 1) \<subseteq> ?D"
  proof -
    have "adj (?A i) ** X ** ?A j \<in> ?D" if "X \<in> ?D" for i j X
    proof (rule map_into_span[where f = "\<lambda>Y. adj (?A i) ** Y ** ?A j" and g = "\<lambda>c. c", OF _ _ that])
      fix Y :: "complex ^ 2 ^ 2" assume "Y \<in> range (\<lambda>i. unit_matrix (i, i))"
      then obtain m where Y: "Y = unit_matrix (m, m)" by blast
      have "adj (?A i) ** Y ** ?A j = (if i = m \<and> m = j then unit_matrix (i, i) else 0)" unfolding Y dephasing_kraus_def adj_unit unit_mult by (auto simp: unit_mult)
      thus "adj (?A i) ** Y ** ?A j \<in> ?D" by (auto intro: mspace.span_zero mspace.span_base[OF rangeI])
    qed (simp_all add: matrix_add_ldistrib matrix_add_rdistrib mult_mscale)
    thus ?thesis unfolding power_system.simps(2)[of _ 1] 1 by (intro mspace.span_minimal mspace.subspace_span) blast
  qed
  hence s: "power_system ?A 1 = power_system ?A (Suc 1)" using power_system_Suc[OF dephasing_channel(1), of 1] 1 by blast
  show c: "power_system ?A k = power_system ?A 1" if "1 \<le> k" for k using power_system_constant[OF s, of "k - 1"] that by simp
  have n: "\<not> (i = 1 \<and> i = 2)" for i :: 2 by auto
  have "X $ 1 $ 2 = 0" if "X \<in> ?D" for X :: "complex ^ 2 ^ 2"
    using that by (induction rule: mspace.span_induct_alt) (auto simp: n)
  hence "unit_matrix (1, 2) \<notin> ?D" by fastforce
  thus "power_system ?A 2 \<noteq> UNIV" using c[of 2] 1 by auto
  have u: "unit_matrix (i, j) \<in> power_system ?B 2" for i j
  proof -
    have "unit_matrix (1, 1) \<in> power_system ?B 1" unfolding 2 1 by (rule mspace.span_base) blast
    hence "adj (?B i) ** unit_matrix (1, 1) ** ?B j \<in> power_system ?B (Suc 1)" by (rule power_system_sandwich)
    moreover have "adj (?B i) ** unit_matrix (1, 1) ** ?B j = mscale (1 / 2) (unit_matrix (i, j))"
    proof -
      have q: "complex_of_real (1 / sqrt 2) * of_real (1 / sqrt 2) = 1 / 2" unfolding of_real_mult[symmetric] by (simp del: of_real_mult)
      have "(adj hadamard ** unit_matrix (1, 1) ** hadamard) $ a $ b = cnj (hadamard $ 1 $ a) * hadamard $ 1 $ b" for a b
        by (simp add: matrix_matrix_mult_def sum_2 adj_def)
      also have "cnj (hadamard $ 1 $ a) * hadamard $ 1 $ b = 1 / 2" for a b unfolding hadamard_def using q by simp
      finally have half: "adj hadamard ** unit_matrix (1, 1) ** hadamard = (\<chi> a b. 1 / 2)" by (simp add: vec_eq_iff)
      have "adj (?B i) ** unit_matrix (1, 1) ** ?B j = adj (?A i) ** (\<chi> a b. 1 / 2) ** ?A j" unfolding half[symmetric] by (rule B)
      moreover have "unit_matrix (i, i) ** (\<chi> a b. 1 / 2) ** unit_matrix (j, j) = mscale (1 / 2) (unit_matrix (i, j))"
        using exhaust_2[of i] exhaust_2[of j] by (elim disjE) (simp_all add: vec_eq_iff forall_2 matrix_matrix_mult_def sum_2)
      ultimately show ?thesis by (simp only: dephasing_kraus_def adj_unit)
    qed
    ultimately have "mscale 2 (mscale (1 / 2) (unit_matrix (i, j))) \<in> power_system ?B (Suc 1)" using mspace.subspace_scale[OF subspace_power_system] by metis
    thus ?thesis by (simp add: numeral_2_eq_2)
  qed
  have "X \<in> power_system ?B 2" for X
  proof -
    have "X = (\<Sum>p\<in>UNIV. mscale (X $ fst p $ snd p) (unit_matrix p))"
      by (simp add: vec_eq_iff sum_matrix_entry if_distrib[of "\<lambda>x. _ * x"] sum.delta cong: if_cong)
    also have "\<dots> \<in> power_system ?B 2"
      by (intro mspace.subspace_sum mspace.subspace_scale subspace_power_system) (metis u prod.collapse)
    finally show ?thesis .
  qed
  thus "power_system ?B 2 = UNIV" by blast
qed

theorem number_of_powers_two: "number_of_powers TYPE(2) = 2"
proof (rule antisym)
  show "number_of_powers TYPE(2) \<le> 2" using number_of_powers_le[OF square_powers_decide, where 'd = 2] by simp
  have "1 < number_of_powers TYPE(2)"
  proof (rule number_of_powers_gt[OF dephasing_channel(1,2)])
    show "power_system dephasing_kraus k = power_system (\<lambda>i. hadamard ** dephasing_kraus i) k" if "1 \<le> k" "k \<le> 1" for k
      using dephasing_example(2) that by (metis le_antisym)
    show "power_system dephasing_kraus 2 \<noteq> power_system (\<lambda>i. hadamard ** dephasing_kraus i) 2" using dephasing_example(4,5) by simp
  qed
  thus "2 \<le> number_of_powers TYPE(2)" by simp
qed

subsection \<open>Two classical channels on five symbols\<close>

text \<open>A relation on $\{0,\dots,n-1\}$ as a list of arrows, and the pairs with a common output after $k$ steps.\<close>

fun output_pairs :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "output_pairs n L 0 = map (\<lambda>x. (x, x)) [0..<n]"
| "output_pairs n L (Suc k) = (let C = output_pairs n L k in
     [(x, y). x \<leftarrow> [0..<n], y \<leftarrow> [0..<n], list_ex (\<lambda>(a, u). a = x \<and> list_ex (\<lambda>(b, v). b = y \<and> (u, v) \<in> set C) L) L])"

lemma output_pairs_correct:
  fixes h :: "'a \<Rightarrow> nat"
  assumes h: "bij_betw h UNIV {..<n}" and L: "\<And>a b. (a, b) \<in> set L \<Longrightarrow> b < n"
  shows "common_output (\<lambda>x y. (h x, h y) \<in> set L) k x y \<longleftrightarrow> (h x, h y) \<in> set (output_pairs n L k)"
proof (induction k arbitrary: x y)
  case 0
  have "h x < n" using h unfolding bij_betw_def by blast
  thus ?case using inj_eq[of h x y] h unfolding bij_betw_def by (auto simp: image_iff)
next
  case (Suc k)
  have l: "h x < n" for x using h unfolding bij_betw_def by blast
  have s: "\<exists>u. h u = b" if "b < n" for b using that h unfolding bij_betw_def by (metis imageE lessThan_iff)
  have "common_output (\<lambda>x y. (h x, h y) \<in> set L) (Suc k) x y \<longleftrightarrow> (\<exists>u v. (h x, h u) \<in> set L \<and> (h y, h v) \<in> set L \<and> (h u, h v) \<in> set (output_pairs n L k))"
    unfolding common_output_Suc Suc.IH ..
  also have "\<dots> \<longleftrightarrow> (\<exists>u v. (h x, u) \<in> set L \<and> (h y, v) \<in> set L \<and> (u, v) \<in> set (output_pairs n L k))" using s L by metis
  also have "\<dots> \<longleftrightarrow> (h x, h y) \<in> set (output_pairs n L (Suc k))" using l by (auto simp: Let_def list_ex_iff)
  finally show ?case .
qed

definition five_first :: "(nat \<times> nat) list" where "five_first = [(0, 2), (0, 4), (1, 2), (2, 0), (3, 1), (4, 3)]"
definition five_second :: "(nat \<times> nat) list" where "five_second = [(0, 3), (0, 4), (1, 3), (2, 0), (3, 1), (4, 2)]"

theorem pair_dimension_5:
  "\<exists>p q :: 5 \<Rightarrow> 5 \<Rightarrow> real. stochastic p \<and> stochastic q \<and> (\<forall>k<6. power_system (classical_kraus p) k = power_system (classical_kraus q) k) \<and>
     power_system (classical_kraus p) 6 \<noteq> power_system (classical_kraus q) 6"
proof -
  obtain h :: "5 \<Rightarrow> nat" where h: "bij_betw h UNIV {..<5}" using ex_bij_betw_finite_nat[of "UNIV :: 5 set"] by (auto simp: atLeast0LessThan)
  have l: "h x < 5" for x using h unfolding bij_betw_def by blast
  have s: "\<exists>u. h u = b" if "b < 5" for b using that h unfolding bij_betw_def by (metis imageE lessThan_iff)
  have tot: "\<exists>y. (h x, h y) \<in> set L" if "\<forall>a<5. \<exists>b<5. (a, b) \<in> set L" for L x using that l[of x] s by metis
  have c: "\<forall>a<5. \<exists>b<5. (a, b) \<in> set five_first" "\<forall>a<5. \<exists>b<5. (a, b) \<in> set five_second"
    unfolding five_first_def five_second_def by (simp_all add: numeral_eq_Suc All_less_Suc Ex_less_Suc)
  obtain p q :: "5 \<Rightarrow> 5 \<Rightarrow> real" where p: "stochastic p" "support p = (\<lambda>x y. (h x, h y) \<in> set five_first)" and q: "stochastic q" "support q = (\<lambda>x y. (h x, h y) \<in> set five_second)"
    using stochastic_with_support[of "\<lambda>x y. (h x, h y) \<in> set five_first", OF tot[OF c(1)]] stochastic_with_support[of "\<lambda>x y. (h x, h y) \<in> set five_second", OF tot[OF c(2)]] by metis
  have L: "b < 5" if "(a, b) \<in> set five_first" for a b using that by (auto simp: five_first_def)
  have M: "b < 5" if "(a, b) \<in> set five_second" for a b using that by (auto simp: five_second_def)
  have P: "common_output (\<lambda>x y. (h x, h y) \<in> set five_first) k x y \<longleftrightarrow> (h x, h y) \<in> set (output_pairs 5 five_first k)"
    "common_output (\<lambda>x y. (h x, h y) \<in> set five_second) k x y \<longleftrightarrow> (h x, h y) \<in> set (output_pairs 5 five_second k)" for k x y
    by (rule output_pairs_correct[OF h], erule L, rule output_pairs_correct[OF h], erule M)
  have same: "\<forall>k\<in>set [1, 2, 3, 4, 5]. output_pairs 5 five_first k = output_pairs 5 five_second k" by code_simp
  have diff: "\<exists>(a, b)\<in>set (output_pairs 5 five_first 6 @ output_pairs 5 five_second 6). a < 5 \<and> b < 5 \<and> ((a, b) \<in> set (output_pairs 5 five_first 6)) \<noteq> ((a, b) \<in> set (output_pairs 5 five_second 6))" by code_simp
  have "power_system (classical_kraus p) k = power_system (classical_kraus q) k" if "k < 6" for k
  proof (cases "k = 0")
    case False
    hence "k \<in> set [1, 2, 3, 4, 5]" using that by auto
    hence "output_pairs 5 five_first k = output_pairs 5 five_second k" using same by blast
    hence "common_output (support p) k = common_output (support q) k" unfolding p(2) q(2) by (intro ext) (simp only: P)
    moreover have "1 \<le> k" using False by simp
    ultimately show ?thesis using classical_systems_eq_iff[OF p(1) q(1)] by blast
  qed simp
  moreover have "power_system (classical_kraus p) 6 \<noteq> power_system (classical_kraus q) 6"
  proof
    assume "power_system (classical_kraus p) 6 = power_system (classical_kraus q) 6"
    hence e: "common_output (support p) 6 = common_output (support q) 6" using classical_systems_eq_iff[OF p(1) q(1), of 6] by simp
    obtain a b where ab: "a < 5" "b < 5" "(a, b) \<in> set (output_pairs 5 five_first 6) \<longleftrightarrow> (a, b) \<notin> set (output_pairs 5 five_second 6)" using diff by (auto simp:)
    obtain u v where "h u = a" "h v = b" using s ab(1,2) by metis
    hence "common_output (support p) 6 u v \<longleftrightarrow> (a, b) \<in> set (output_pairs 5 five_first 6)"
      "common_output (support q) 6 u v \<longleftrightarrow> (a, b) \<in> set (output_pairs 5 five_second 6)" unfolding p(2) q(2) P by (simp_all only:)
    thus False using ab(3) unfolding e by blast
  qed
  ultimately show ?thesis using p(1) q(1) by blast
qed

lemma first_difference_bound:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes "channel A" "channel B" and e: "\<forall>k<Suc m. power_system A k = power_system B k" and ne: "power_system A (Suc m) \<noteq> power_system B (Suc m)"
  shows "Suc m \<le> number_of_powers TYPE('d)"
  using number_of_powers_gt[OF assms(1,2) _ ne, of m] e by simp

theorem small_lower_bounds:
  "5 \<le> number_of_powers TYPE(4)" "6 \<le> number_of_powers TYPE(5)" "8 \<le> number_of_powers TYPE(6)"
  "10 \<le> number_of_powers TYPE(7)" "11 \<le> number_of_powers TYPE(8)" "13 \<le> number_of_powers TYPE(9)"
proof -
  note g = first_difference_bound
  have "4 < number_of_powers TYPE(4)" using four_powers_are_not_enough number_of_powers_gt by (metis order_refl)
  thus "5 \<le> number_of_powers TYPE(4)" by simp
  show "6 \<le> number_of_powers TYPE(5)" using pair_dimension_5 g[where m = 5] classical_channel by (metis eval_nat_numeral(2,3) semiring_norm(26,27,28))
  show "8 \<le> number_of_powers TYPE(6)" using pair_dimension_6 g[where m = 7] by (auto simp: numeral_eq_Suc)
  show "10 \<le> number_of_powers TYPE(7)" using pair_dimension_7 g[where m = 9] by (auto simp: numeral_eq_Suc)
  show "11 \<le> number_of_powers TYPE(8)" using pair_dimension_8 g[where m = 10] by (auto simp: numeral_eq_Suc)
  show "13 \<le> number_of_powers TYPE(9)" using pair_dimension_9 g[where m = 12] by (auto simp: numeral_eq_Suc)
qed

end

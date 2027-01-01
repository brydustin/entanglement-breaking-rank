theory Dimension_Four_Powers
  imports Classical_Channels
begin

section \<open>Two channels in dimension four that agree for exactly four powers\<close>

lemma power_system_Suc_generated:
  assumes "power_system A k = mspace.span G"
  shows "power_system A (Suc k) = mspace.span {adj (A i) ** X ** A j |i j X. X \<in> G}"
proof
  have "adj (A i) ** X ** A j \<in> mspace.span {adj (A i) ** X ** A j |i j X. X \<in> G}" if "X \<in> power_system A k" for i j X
    by (rule sandwich_in_span[OF that[unfolded assms]], rule mspace.span_base) blast
  thus "power_system A (Suc k) \<subseteq> mspace.span {adj (A i) ** X ** A j |i j X. X \<in> G}"
    unfolding power_system.simps by (intro mspace.span_minimal mspace.subspace_span) blast
  show "mspace.span {adj (A i) ** X ** A j |i j X. X \<in> G} \<subseteq> power_system A (Suc k)"
    unfolding power_system.simps assms by (intro mspace.span_mono) (blast intro: mspace.span_base)
qed

text \<open>The matrices whose entries vanish outside a relation $C$.\<close>

definition pattern :: "('d::finite \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "pattern C = {X. \<forall>x y. \<not> C x y \<longrightarrow> X $ x $ y = 0}"

lemma subspace_pattern: "mspace.subspace (pattern C)"
  by (rule mspace.subspaceI) (auto simp: pattern_def)

lemma matrix_units: "X = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. mscale (X $ x $ y) (unit_matrix (x, y)))" for X :: "complex ^ 'd::finite ^ 'd"
proof -
  have "(\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. X $ x $ y * (if (i, j) = (x, y) then 1 else 0)) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = j then (if x = i then X $ x $ y else 0) else 0)" for i j
    by (intro sum.cong refl) auto
  thus ?thesis by (simp add: vec_eq_iff sum_matrix_entry)
qed

lemma pattern_subset:
  assumes S: "mspace.subspace S" and u: "\<And>x y. C x y \<Longrightarrow> unit_matrix (x, y) \<in> S"
  shows "pattern C \<subseteq> S"
proof
  fix X assume X: "X \<in> pattern C"
  have "mscale (X $ x $ y) (unit_matrix (x, y)) \<in> S" for x y
  proof (cases "C x y")
    case True thus ?thesis by (intro mspace.subspace_scale[OF S] u)
  next
    case False
    hence "X $ x $ y = 0" using X by (simp add: pattern_def)
    hence "mscale (X $ x $ y) (unit_matrix (x, y)) = 0" by (simp add: vec_eq_iff)
    thus ?thesis by (simp only: mspace.subspace_0[OF S])
  qed
  hence "(\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. mscale (X $ x $ y) (unit_matrix (x, y))) \<in> S" by (intro mspace.subspace_sum[OF S])
  thus "X \<in> S" by (subst matrix_units)
qed

lemma pattern_eq_iff: "pattern C = pattern D \<longleftrightarrow> C = D"
proof
  assume h: "pattern C = pattern D"
  have "unit_matrix (x, y) \<in> pattern C \<longleftrightarrow> C x y" for x y and C :: "'a \<Rightarrow> 'a \<Rightarrow> bool" by (auto simp: pattern_def)
  hence "C x y = D x y" for x y using h by blast
  thus "C = D" by blast
qed simp

subsection \<open>The two channels\<close>

text \<open>The rows of the matrices below are the vectors $V^*e_i$ and $W^*e_i$ of the paper, and $P$ is the projection onto
$\mathrm{span}\{e_0,e_3\}$.  The Kraus operators are $VP$, $V(I-P)$ and $WP$, $W(I-P)$.\<close>

definition first_matrix :: "real \<Rightarrow> real \<Rightarrow> complex ^ 4 ^ 4" where
  "first_matrix c s = (\<chi> i j. if i = 1 then (if j = 4 then 1 else 0)
     else if i = 2 then (if j = 1 then - of_real s else if j = 2 then of_real c else 0)
     else if i = 3 then (if j = 1 then of_real c else if j = 2 then of_real s else 0)
     else (if j = 3 then 1 else 0))"

definition second_matrix :: "real \<Rightarrow> real \<Rightarrow> complex ^ 4 ^ 4" where
  "second_matrix c s = (\<chi> i j. if i = 1 then (if j = 1 then of_real c else if j = 2 then of_real s else 0)
     else if i = 2 then (if j = 4 then 1 else 0)
     else if i = 3 then (if j = 3 then 1 else 0)
     else (if j = 1 then - of_real s else if j = 2 then of_real c else 0))"

definition side :: "4 \<Rightarrow> bool" where
  "side x \<longleftrightarrow> x = 1 \<or> x = 4"

definition cut_kraus :: "complex ^ 4 ^ 4 \<Rightarrow> bool \<Rightarrow> complex ^ 4 ^ 4" where
  "cut_kraus V b = (\<chi> i j. if side j = b then V $ i $ j else 0)"

lemma cut_sandwich:
  "(adj (cut_kraus V a) ** X ** cut_kraus V b) $ x $ y = (if side x = a \<and> side y = b then (adj V ** X ** V) $ x $ y else 0)"
  by (simp add: matrix_matrix_mult_def adj_def cut_kraus_def)


lemma conjugated_entry: "(adj V ** X ** V) $ x $ y = (\<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. cnj (V $ i $ x) * X $ i $ j * V $ j $ y)" for V X :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_matrix_mult_def adj_def sum_distrib_right)

lemma conjugated_unit: "(adj V ** unit_matrix (i, j) ** V) $ x $ y = cnj (V $ i $ x) * V $ j $ y" for V :: "complex ^ 'd::finite ^ 'd"
proof -
  have "(\<Sum>l\<in>UNIV. \<Sum>k\<in>UNIV. cnj (V $ k $ x) * unit_matrix (i, j) $ k $ l * V $ l $ y) = (\<Sum>l\<in>UNIV. \<Sum>k\<in>UNIV. if k = i then (if l = j then cnj (V $ k $ x) * V $ l $ y else 0) else 0)"
    by (intro sum.cong refl) auto
  thus ?thesis unfolding conjugated_entry by simp
qed

lemma unit_step:
  assumes u: "unit_matrix (i, j) \<in> power_system (cut_kraus V) k" and nz: "cnj (V $ i $ x) * V $ j $ y \<noteq> 0"
    and only: "\<forall>x' y'. side x' = side x \<and> side y' = side y \<and> (x', y') \<noteq> (x, y) \<longrightarrow> cnj (V $ i $ x') * V $ j $ y' = 0"
  shows "unit_matrix (x, y) \<in> power_system (cut_kraus V) (Suc k)"
proof -
  let ?c = "cnj (V $ i $ x) * V $ j $ y"
  let ?Y = "adj (cut_kraus V (side x)) ** unit_matrix (i, j) ** cut_kraus V (side y)"
  have "?Y $ x' $ y' = mscale ?c (unit_matrix (x, y)) $ x' $ y'" for x' y'
    unfolding cut_sandwich conjugated_unit using only by auto
  hence "mscale (1 / ?c) ?Y = unit_matrix (x, y)" using nz by (simp add: vec_eq_iff)
  moreover have "mscale (1 / ?c) ?Y \<in> power_system (cut_kraus V) (Suc k)"
    by (intro mspace.subspace_scale[OF subspace_power_system] power_system_sandwich u)
  ultimately show ?thesis by simp
qed

lemma power_system_in_pattern:
  assumes "power_system (cut_kraus V) k \<subseteq> S"
    and "\<And>X x y. X \<in> S \<Longrightarrow> \<not> C x y \<Longrightarrow> (adj V ** X ** V) $ x $ y = 0"
  shows "power_system (cut_kraus V) (Suc k) \<subseteq> pattern C"
  unfolding power_system.simps
proof (intro mspace.span_minimal subspace_pattern subsetI)
  fix Y assume "Y \<in> {adj (cut_kraus V i) ** X ** cut_kraus V j |i j X. X \<in> power_system (cut_kraus V) k}"
  then obtain i j X where Y: "Y = adj (cut_kraus V i) ** X ** cut_kraus V j" "X \<in> S" using assms(1) by blast
  show "Y \<in> pattern C" unfolding pattern_def Y(1) mem_Collect_eq cut_sandwich using assms(2)[OF Y(2)] by auto
qed

lemma cut_one:
  assumes "adj V ** V = mat 1"
  shows "(adj (cut_kraus V i) ** cut_kraus V j) $ x $ y = (if side x = i \<and> side y = j \<and> x = y then 1 else 0)"
proof -
  have "(adj (cut_kraus V i) ** cut_kraus V j) $ x $ y = (if side x = i \<and> side y = j then (mat 1 :: complex ^ 4 ^ 4) $ x $ y else 0)"
    using cut_sandwich[of V i "mat 1" j x y] assms by simp
  thus ?thesis by (auto simp: mat_def)
qed

lemma cut_channel:
  assumes "adj V ** V = mat 1"
  shows "channel (cut_kraus V)"
proof -
  have "(\<Sum>b\<in>UNIV. (adj (cut_kraus V b) ** cut_kraus V b) $ x $ y) = (mat 1 :: complex ^ 4 ^ 4) $ x $ y" for x y
    unfolding cut_one[OF assms] by (auto simp: UNIV_bool mat_def)
  thus ?thesis by (simp add: channel_def vec_eq_iff sum_matrix_entry)
qed

lemma isometries:
  assumes "c\<^sup>2 + s\<^sup>2 = 1"
  shows "adj (first_matrix c s) ** first_matrix c s = mat 1" "adj (second_matrix c s) ** second_matrix c s = mat 1"
proof -
  have e: "complex_of_real c * of_real c + of_real s * of_real s = 1" "complex_of_real s * of_real s + of_real c * of_real c = 1"
    using assms unfolding of_real_mult[symmetric] of_real_add[symmetric] by (simp_all add: power2_eq_square add.commute)
  show "adj (first_matrix c s) ** first_matrix c s = mat 1" "adj (second_matrix c s) ** second_matrix c s = mat 1"
    by (simp_all add: vec_eq_iff forall_4 matrix_matrix_mult_def adj_def sum_4 mat_def first_matrix_def second_matrix_def e mult.commute)
qed


text \<open>The relations that describe $S_2$, $S_3$, and $S_4$, with indices $1,2,3,4$ for $e_0,e_1,e_2,e_3$.\<close>

definition third_pattern :: "4 \<Rightarrow> 4 \<Rightarrow> bool" where
  "third_pattern x y \<longleftrightarrow> x = y \<or> x \<noteq> 3 \<and> x \<noteq> 4 \<and> y \<noteq> 3 \<and> y \<noteq> 4"

definition fourth_pattern :: "4 \<Rightarrow> 4 \<Rightarrow> bool" where
  "fourth_pattern x y \<longleftrightarrow> x = y \<or> x \<noteq> 3 \<and> y \<noteq> 3"

definition half_diagonal :: "(complex ^ 4 ^ 4) set" where
  "half_diagonal = {X \<in> pattern (=). X $ 1 $ 1 = X $ 4 $ 4 \<and> X $ 2 $ 2 = X $ 3 $ 3}"

lemma first_system: "adj V ** V = mat 1 \<Longrightarrow> power_system (cut_kraus V) (Suc 0) \<subseteq> half_diagonal"
proof -
  assume V: "adj V ** V = mat 1"
  have "mspace.subspace half_diagonal"
    by (rule mspace.subspaceI) (auto simp: half_diagonal_def pattern_def)
  moreover have "adj (cut_kraus V i) ** mat 1 ** cut_kraus V j \<in> half_diagonal" for i j
    unfolding half_diagonal_def pattern_def by (simp add: cut_one[OF V]) (simp add: side_def)
  ultimately show ?thesis
    unfolding power_system_Suc_generated[OF power_system.simps(1)] by (intro mspace.span_minimal) blast+
qed

lemma second_system_member:
  assumes V: "adj V ** V = mat 1" and u: "\<And>x y. (if side x = b \<and> side y = b then (\<Sum>i\<in>UNIV. if side i = a then cnj (V $ i $ x) * V $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)"
  shows "unit_matrix (z, z) \<in> power_system (cut_kraus V) (Suc (Suc 0))"
proof -
  let ?T = "adj (cut_kraus V a) ** mat 1 ** cut_kraus V a"
  have "?T \<in> power_system (cut_kraus V) (Suc 0)" by (rule power_system_sandwich) (simp add: mspace.span_base)
  hence "adj (cut_kraus V b) ** ?T ** cut_kraus V b \<in> power_system (cut_kraus V) (Suc (Suc 0))" by (rule power_system_sandwich)
  moreover have "(adj (cut_kraus V b) ** ?T ** cut_kraus V b) $ x $ y = unit_matrix (z, z) $ x $ y" for x y
  proof -
    have T: "?T $ i $ j = (if j = i then (if side i = a then 1 else 0) else 0)" for i j by (simp add: cut_one[OF V])
    have "(adj V ** ?T ** V) $ x $ y = (\<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. if i = j then (if side j = a then cnj (V $ j $ x) * V $ j $ y else 0) else 0)"
      unfolding conjugated_entry[of V ?T] T by (intro sum.cong refl) auto
    also have "\<dots> = (\<Sum>i\<in>UNIV. if side i = a then cnj (V $ i $ x) * V $ i $ y else 0)" by simp
    finally show ?thesis unfolding cut_sandwich[of V b ?T b x y] by (simp only: u) simp
  qed
  hence "adj (cut_kraus V b) ** ?T ** cut_kraus V b = unit_matrix (z, z)" by (simp add: vec_eq_iff)
  ultimately show ?thesis by simp
qed

text \<open>The systems of both channels.\<close>

lemma systems_from_patterns:
  fixes V :: "complex ^ 4 ^ 4"
  defines "S \<equiv> power_system (cut_kraus V)"
  assumes V: "adj V ** V = mat 1"
    and two: "\<And>X x y. X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> (adj V ** X ** V) $ x $ y = 0"
    and diag: "\<And>z. \<exists>a b. \<forall>x y. (if side x = b \<and> side y = b then (\<Sum>i\<in>UNIV. if side i = a then cnj (V $ i $ x) * V $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)"
    and three: "\<And>X x y. X \<in> pattern (=) \<Longrightarrow> \<not> third_pattern x y \<Longrightarrow> (adj V ** X ** V) $ x $ y = 0"
    and edge: "\<exists>i. cnj (V $ i $ 1) * V $ i $ 2 \<noteq> 0"
    and four: "\<And>X x y. X \<in> pattern third_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj V ** X ** V) $ x $ y = 0"
    and edges: "unit_matrix (1, 2) \<in> S 3 \<Longrightarrow> unit_matrix (1, 4) \<in> S 4" "unit_matrix (1, 2) \<in> S 3 \<Longrightarrow> unit_matrix (2, 4) \<in> S 4"
  shows "S 2 = pattern (=)" "S 3 = pattern third_pattern" "S 4 = pattern fourth_pattern"
proof -
  have ch: "channel (cut_kraus V)" by (rule cut_channel[OF V])
  have mono: "S k \<subseteq> S l" if "k \<le> l" for k l unfolding S_def by (rule power_system_mono[OF ch that])
  have sub: "mspace.subspace (S k)" for k unfolding S_def by (rule subspace_power_system)
  have flip: "unit_matrix (y, x) \<in> S k" if "unit_matrix (x, y) \<in> S k" for x y k
    using power_system_adj[OF that[unfolded S_def]] unfolding adj_unit S_def .
  have n: "2 = Suc (Suc 0)" "3 = Suc 2" "4 = Suc 3" by simp_all
  have u2: "unit_matrix (z, z) \<in> S 2" for z
  proof -
    obtain a b where "\<forall>x y. (if side x = b \<and> side y = b then (\<Sum>i\<in>UNIV. if side i = a then cnj (V $ i $ x) * V $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)" using diag by blast
    thus ?thesis unfolding S_def n(1) by (intro second_system_member[OF V]) blast
  qed
  show s2: "S 2 = pattern (=)"
  proof
    show "S 2 \<subseteq> pattern (=)" unfolding S_def n(1) by (rule power_system_in_pattern[OF first_system[OF V] two])
    show "pattern (=) \<subseteq> S 2" by (rule pattern_subset[OF sub]) (simp add: u2)
  qed
  have u3: "unit_matrix (1, 2) \<in> S 3"
  proof -
    obtain i where i: "cnj (V $ i $ 1) * V $ i $ 2 \<noteq> 0" using edge by blast
    have z: "cnj (V $ i $ x) * V $ i $ y = 0" if "\<not> third_pattern x y" for x y
      using three[of "unit_matrix (i, i)" x y] that unfolding conjugated_unit by (simp add: pattern_def)
    have "\<forall>x y. side x = side 1 \<and> side y = side 2 \<and> (x, y) \<noteq> (1, 2) \<longrightarrow> \<not> third_pattern x y"
      unfolding forall_4 by (simp add: side_def third_pattern_def)
    hence "\<forall>x y. side x = side 1 \<and> side y = side 2 \<and> (x, y) \<noteq> (1, 2) \<longrightarrow> cnj (V $ i $ x) * V $ i $ y = 0" using z by blast
    from unit_step[OF u2[unfolded S_def] i this] show ?thesis unfolding S_def n(2) .
  qed
  show s3: "S 3 = pattern third_pattern"
  proof
    show "S 3 \<subseteq> pattern third_pattern" unfolding S_def n(2) by (rule power_system_in_pattern[OF equalityD1[OF s2[unfolded S_def]] three])
    have "\<forall>x y. third_pattern x y \<longrightarrow> x = y \<or> (x, y) = (1, 2) \<or> (x, y) = (2, 1)" unfolding forall_4 by (simp add: third_pattern_def)
    thus "pattern third_pattern \<subseteq> S 3" using u2 mono[of 2 3] u3 flip[OF u3] by (intro pattern_subset[OF sub]) auto
  qed
  show "S 4 = pattern fourth_pattern"
  proof
    show "S 4 \<subseteq> pattern fourth_pattern" unfolding S_def n(3) by (rule power_system_in_pattern[OF equalityD1[OF s3[unfolded S_def]] four])
    have "\<forall>x y. fourth_pattern x y \<longrightarrow> x = y \<or> (x, y) = (1, 2) \<or> (x, y) = (2, 1) \<or> (x, y) = (1, 4) \<or> (x, y) = (4, 1) \<or> (x, y) = (2, 4) \<or> (x, y) = (4, 2)"
      unfolding forall_4 by (simp add: fourth_pattern_def)
    hence cases: "x = y \<or> (x, y) = (1, 2) \<or> (x, y) = (2, 1) \<or> (x, y) = (1, 4) \<or> (x, y) = (4, 1) \<or> (x, y) = (2, 4) \<or> (x, y) = (4, 2)" if "fourth_pattern x y" for x y using that by blast
    have d: "unit_matrix (z, z) \<in> S 4" for z using mono[of 2 4] u2 by auto
    have u: "unit_matrix (1, 2) \<in> S 4" using mono[of 3 4] u3 by auto
    have v: "unit_matrix (1, 4) \<in> S 4" "unit_matrix (2, 4) \<in> S 4" by (rule edges[OF u3])+
    show "pattern fourth_pattern \<subseteq> S 4"
    proof (rule pattern_subset[OF sub])
      fix x y :: 4 assume "fourth_pattern x y"
      from cases[OF this] show "unit_matrix (x, y) \<in> S 4"
        by (elim disjE) (simp_all only: d u v flip[OF u] flip[OF v(1)] flip[OF v(2)])
    qed
  qed
qed


lemma half_diagonal_entries: "X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> X $ x $ y = 0" "X \<in> half_diagonal \<Longrightarrow> X $ 1 $ 1 = X $ 4 $ 4" "X \<in> half_diagonal \<Longrightarrow> X $ 2 $ 2 = X $ 3 $ 3"
  by (simp_all add: half_diagonal_def pattern_def)

lemma pattern_entry: "X \<in> pattern C \<Longrightarrow> \<not> C x y \<Longrightarrow> X $ x $ y = 0"
  by (simp add: pattern_def)

lemma first_matrix_rows:
  "first_matrix c s $ 1 $ j = (if j = 4 then 1 else 0)"
  "first_matrix c s $ 2 $ j = (if j = 1 then - of_real s else if j = 2 then of_real c else 0)"
  "first_matrix c s $ 3 $ j = (if j = 1 then of_real c else if j = 2 then of_real s else 0)"
  "first_matrix c s $ 4 $ j = (if j = 3 then 1 else 0)"
  by (simp_all add: first_matrix_def)

lemma second_matrix_rows:
  "second_matrix c s $ 1 $ j = (if j = 1 then of_real c else if j = 2 then of_real s else 0)"
  "second_matrix c s $ 2 $ j = (if j = 4 then 1 else 0)"
  "second_matrix c s $ 3 $ j = (if j = 3 then 1 else 0)"
  "second_matrix c s $ 4 $ j = (if j = 1 then - of_real s else if j = 2 then of_real c else 0)"
  by (simp_all add: second_matrix_def)

lemma first_matrix_patterns:
  shows "X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0"
    and "X \<in> pattern (=) \<Longrightarrow> \<not> third_pattern x y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0"
    and "X \<in> pattern third_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0"
proof -
  have A: "\<forall>x y. x \<noteq> y \<longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" if "X \<in> half_diagonal"
    unfolding conjugated_entry sum_4 first_matrix_rows forall_4 using half_diagonal_entries[OF that] by (simp add: algebra_simps)
  show "X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" using A by blast
  have B: "\<forall>x y. \<not> third_pattern x y \<longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" if "X \<in> pattern (=)"
    unfolding conjugated_entry sum_4 first_matrix_rows forall_4 third_pattern_def using pattern_entry[OF that] by simp
  show "X \<in> pattern (=) \<Longrightarrow> \<not> third_pattern x y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" using B by blast
  have C: "\<forall>x y. \<not> fourth_pattern x y \<longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" if "X \<in> pattern third_pattern"
    unfolding conjugated_entry sum_4 first_matrix_rows forall_4 fourth_pattern_def using pattern_entry[OF that, unfolded third_pattern_def] by simp
  show "X \<in> pattern third_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj (first_matrix c s) ** X ** first_matrix c s) $ x $ y = 0" using C by blast
qed

lemma second_matrix_patterns:
  shows "X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0"
    and "X \<in> pattern (=) \<Longrightarrow> \<not> third_pattern x y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0"
    and "X \<in> pattern fourth_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0"
proof -
  have A: "\<forall>x y. x \<noteq> y \<longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" if "X \<in> half_diagonal"
    unfolding conjugated_entry sum_4 second_matrix_rows forall_4 using half_diagonal_entries[OF that] by (simp add: algebra_simps)
  show "X \<in> half_diagonal \<Longrightarrow> x \<noteq> y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" using A by blast
  have B: "\<forall>x y. \<not> third_pattern x y \<longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" if "X \<in> pattern (=)"
    unfolding conjugated_entry sum_4 second_matrix_rows forall_4 third_pattern_def using pattern_entry[OF that] by simp
  show "X \<in> pattern (=) \<Longrightarrow> \<not> third_pattern x y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" using B by blast
  have C: "\<forall>x y. \<not> fourth_pattern x y \<longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" if "X \<in> pattern fourth_pattern"
    unfolding conjugated_entry sum_4 second_matrix_rows forall_4 fourth_pattern_def using pattern_entry[OF that, unfolded fourth_pattern_def] by simp
  show "X \<in> pattern fourth_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" using C by blast
qed


lemma pattern_mono: "(\<And>x y. C x y \<Longrightarrow> D x y) \<Longrightarrow> pattern C \<subseteq> pattern D"
  by (auto simp: pattern_def)

theorem dimension_four_powers:
  fixes c s :: real
  assumes cs: "c\<^sup>2 + s\<^sup>2 = 1" and c: "c \<noteq> 0" and s: "s \<noteq> 0"
  defines "A \<equiv> cut_kraus (first_matrix c s)" and "B \<equiv> cut_kraus (second_matrix c s)"
  shows "k \<le> 4 \<Longrightarrow> power_system A k = power_system B k"
    and "5 \<le> k \<Longrightarrow> power_system A k = UNIV"
    and "5 \<le> k \<Longrightarrow> power_system B k \<noteq> UNIV"
proof -
  have e: "complex_of_real c * of_real c + of_real s * of_real s = 1"
    using cs unfolding of_real_mult[symmetric] of_real_add[symmetric] by (simp add: power2_eq_square)
  hence e': "complex_of_real s * of_real s + of_real c * of_real c = 1" by (simp add: add.commute)
  have n: "2 = Suc (Suc 0)" "3 = Suc 2" "4 = Suc 3" "5 = Suc (4 :: nat)" by simp_all
  have V: "adj (first_matrix c s) ** first_matrix c s = mat 1" and W: "adj (second_matrix c s) ** second_matrix c s = mat 1" using isometries[OF cs] .
  have cA: "channel A" and cB: "channel B" unfolding A_def B_def by (rule cut_channel[OF V], rule cut_channel[OF W])
  have diagA: "\<exists>a b. \<forall>x y. (if side x = b \<and> side y = b then (\<Sum>i\<in>UNIV. if side i = a then cnj (first_matrix c s $ i $ x) * first_matrix c s $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)" for z
  proof -
    have "\<forall>z. \<forall>x y. (if side x = side z \<and> side y = side z then (\<Sum>i\<in>UNIV. if side i = (z = 3 \<or> z = 4) then cnj (first_matrix c s $ i $ x) * first_matrix c s $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)"
      unfolding sum_4 first_matrix_rows forall_4 by (simp add: side_def e e' mult.commute)
    thus ?thesis by blast
  qed
  have diagB: "\<exists>a b. \<forall>x y. (if side x = b \<and> side y = b then (\<Sum>i\<in>UNIV. if side i = a then cnj (second_matrix c s $ i $ x) * second_matrix c s $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)" for z
  proof -
    have "\<forall>z. \<forall>x y. (if side x = side z \<and> side y = side z then (\<Sum>i\<in>UNIV. if side i = (z = 1 \<or> z = 2) then cnj (second_matrix c s $ i $ x) * second_matrix c s $ i $ y else 0) else 0) = (if x = z \<and> y = z then 1 else 0)"
      unfolding sum_4 second_matrix_rows forall_4 by (simp add: side_def e e' mult.commute)
    thus ?thesis by blast
  qed
  have edgeA: "\<exists>i. cnj (first_matrix c s $ i $ 1) * first_matrix c s $ i $ 2 \<noteq> 0" by (rule exI[of _ 3]) (simp add: first_matrix_rows c s)
  have edgeB: "\<exists>i. cnj (second_matrix c s $ i $ 1) * second_matrix c s $ i $ 2 \<noteq> 0" by (rule exI[of _ 1]) (simp add: second_matrix_rows c s)
  have le34: "pattern third_pattern \<subseteq> pattern fourth_pattern" by (rule pattern_mono) (auto simp: third_pattern_def fourth_pattern_def)
  have flip: "unit_matrix (y, x) \<in> power_system A k" if "unit_matrix (x, y) \<in> power_system A k" for x y k
    using power_system_adj[OF that] unfolding adj_unit .
  have edgesA: "unit_matrix (1, 4) \<in> power_system A 4" "unit_matrix (2, 4) \<in> power_system A 4" if u: "unit_matrix (1, 2) \<in> power_system A 3"
  proof -
    have "unit_matrix (4, 1) \<in> power_system A (Suc 3)" "unit_matrix (4, 2) \<in> power_system A (Suc 3)"
      unfolding A_def by (rule unit_step[OF u[unfolded A_def]]; simp add: first_matrix_rows forall_4 side_def c s)+
    from flip[OF this(1)] flip[OF this(2)]
    show "unit_matrix (1, 4) \<in> power_system A 4" "unit_matrix (2, 4) \<in> power_system A 4" unfolding n(3) .
  qed
  have edgesB: "unit_matrix (1, 4) \<in> power_system B 4" "unit_matrix (2, 4) \<in> power_system B 4" if u: "unit_matrix (1, 2) \<in> power_system B 3"
    unfolding B_def n(3) by (rule unit_step[OF u[unfolded B_def]]; simp add: second_matrix_rows forall_4 side_def c s)+
  note fA = systems_from_patterns[OF V first_matrix_patterns(1) diagA first_matrix_patterns(2) edgeA first_matrix_patterns(3) edgesA[unfolded A_def], folded A_def]
  have sA: "power_system A 2 = pattern (=)" "power_system A 3 = pattern third_pattern" "power_system A 4 = pattern fourth_pattern"
    by (rule fA; assumption)+
  have four: "X \<in> pattern third_pattern \<Longrightarrow> \<not> fourth_pattern x y \<Longrightarrow> (adj (second_matrix c s) ** X ** second_matrix c s) $ x $ y = 0" for X x y
    using second_matrix_patterns(3) le34 by blast
  note fB = systems_from_patterns[OF W second_matrix_patterns(1) diagB second_matrix_patterns(2) edgeB four edgesB[unfolded B_def], folded B_def]
  have sB: "power_system B 2 = pattern (=)" "power_system B 3 = pattern third_pattern" "power_system B 4 = pattern fourth_pattern"
    by (rule fB; assumption)+
  have s1: "power_system A (Suc 0) = power_system B (Suc 0)"
  proof -
    have "adj (A i) ** mat 1 ** A j = adj (B i) ** mat 1 ** B j" for i j
      by (simp add: vec_eq_iff A_def B_def cut_one[OF V] cut_one[OF W])
    thus ?thesis unfolding power_system_Suc_generated[OF power_system.simps(1)] by simp
  qed
  show "power_system A k = power_system B k" if "k \<le> 4"
  proof -
    have "k = 0 \<or> k = Suc 0 \<or> k = 2 \<or> k = 3 \<or> k = 4" using that by linarith
    thus ?thesis using s1 sA sB by (elim disjE) simp_all
  qed
  have "power_system A 5 = UNIV"
  proof -
    have w: "unit_matrix (1, 4) \<in> power_system A 4" "unit_matrix (2, 4) \<in> power_system A 4" unfolding sA(3) by (simp_all add: pattern_def fourth_pattern_def)
    have u: "unit_matrix (4, 3) \<in> power_system A (Suc 4)" "unit_matrix (1, 3) \<in> power_system A (Suc 4)" "unit_matrix (2, 3) \<in> power_system A (Suc 4)"
      unfolding A_def by (rule unit_step[OF w(1)[unfolded A_def]]; simp add: first_matrix_rows forall_4 side_def c s)
        (rule unit_step[OF w(2)[unfolded A_def]]; simp add: first_matrix_rows forall_4 side_def c s)+
    have f: "unit_matrix (x, y) \<in> power_system A (Suc 4)" if "fourth_pattern x y" for x y
    proof -
      have "unit_matrix (x, y) \<in> power_system A 4" unfolding sA(3) using that by (auto simp: pattern_def)
      thus ?thesis using power_system_Suc[OF cA, of 4] by blast
    qed
    have "\<forall>x y. fourth_pattern x y \<or> (x, y) = (4, 3) \<or> (x, y) = (1, 3) \<or> (x, y) = (2, 3) \<or> (x, y) = (3, 4) \<or> (x, y) = (3, 1) \<or> (x, y) = (3, 2)"
      unfolding forall_4 by (simp add: fourth_pattern_def)
    hence cases: "fourth_pattern x y \<or> (x, y) = (4, 3) \<or> (x, y) = (1, 3) \<or> (x, y) = (2, 3) \<or> (x, y) = (3, 4) \<or> (x, y) = (3, 1) \<or> (x, y) = (3, 2)" for x y by blast
    have "pattern (\<lambda>x y. True) \<subseteq> power_system A (Suc 4)"
    proof (rule pattern_subset[OF subspace_power_system])
      fix x y :: 4
      from cases[of x y] show "unit_matrix (x, y) \<in> power_system A (Suc 4)"
        by (elim disjE) (simp_all only: f u flip[OF u(1)] flip[OF u(2)] flip[OF u(3)])
    qed
    thus ?thesis unfolding n(4) by (auto simp: pattern_def)
  qed
  thus "power_system A k = UNIV" if "5 \<le> k" using power_system_mono[OF cA that] by blast
  have B5: "power_system B 5 = power_system B 4"
  proof
    have "power_system B (Suc 4) \<subseteq> pattern fourth_pattern"
      unfolding B_def by (rule power_system_in_pattern[OF equalityD1[OF sB(3)[unfolded B_def]] second_matrix_patterns(3)])
    thus "power_system B 5 \<subseteq> power_system B 4" unfolding n(4) sB(3) .
    show "power_system B 4 \<subseteq> power_system B 5" by (rule power_system_mono[OF cB]) simp
  qed
  show "power_system B k \<noteq> UNIV" if "5 \<le> k"
  proof -
    have "power_system B (4 + (k - 4)) = power_system B 4" by (rule power_system_constant) (simp only: B5[symmetric] n(4)[symmetric])
    hence "power_system B k = pattern fourth_pattern" using that sB(3) by simp
    moreover have "unit_matrix (3, 1) \<notin> pattern fourth_pattern" by (simp add: pattern_def fourth_pattern_def)
    ultimately show ?thesis by blast
  qed
qed


definition unital :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> bool" where
  "unital A \<longleftrightarrow> kraus_map A (mat 1) = mat 1"

lemma cut_unital:
  assumes "adj V ** V = mat 1"
  shows "unital (cut_kraus V)"
proof -
  have "V ** adj V = mat 1" using assms by (simp only: matrix_left_right_inverse)
  moreover have "(\<Sum>b\<in>UNIV. (cut_kraus V b ** adj (cut_kraus V b)) $ x $ y) = (V ** adj V) $ x $ y" for x y
    by (simp add: UNIV_bool matrix_matrix_mult_def adj_def cut_kraus_def flip: sum.distrib) (intro sum.cong, auto)
  ultimately show ?thesis by (simp add: unital_def kraus_map_def vec_eq_iff sum_matrix_entry)
qed

corollary four_powers_are_not_enough:
  "\<exists>(A :: bool \<Rightarrow> complex ^ 4 ^ 4) (B :: bool \<Rightarrow> complex ^ 4 ^ 4). channel A \<and> channel B \<and> unital A \<and> unital B \<and>
    (\<forall>k\<le>4. power_system A k = power_system B k) \<and> (\<forall>k\<ge>5. power_system A k \<noteq> power_system B k)"
proof -
  have cs: "(3 / 5 :: real)\<^sup>2 + (4 / 5)\<^sup>2 = 1" by (simp add: power2_eq_square)
  have nz: "(3 / 5 :: real) \<noteq> 0" "(4 / 5 :: real) \<noteq> 0" by simp_all
  note V = isometries[OF cs] and P = dimension_four_powers[OF cs nz]
  let ?A = "cut_kraus (first_matrix (3 / 5) (4 / 5))" and ?B = "cut_kraus (second_matrix (3 / 5) (4 / 5))"
  have "power_system ?A k \<noteq> power_system ?B k" if "5 \<le> k" for k using P(2)[OF that] P(3)[OF that] by metis
  hence "channel ?A \<and> channel ?B \<and> unital ?A \<and> unital ?B \<and> (\<forall>k\<le>4. power_system ?A k = power_system ?B k) \<and> (\<forall>k\<ge>5. power_system ?A k \<noteq> power_system ?B k)"
    by (intro conjI allI impI cut_channel cut_unital V P(1))
  thus ?thesis
    by - (rule exI[of _ ?A], rule exI[of _ ?B], assumption)
qed

end

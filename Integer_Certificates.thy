theory Integer_Certificates
  imports Projection_Orbits Positive_Matrices
begin

section \<open>Pairs of channels given by integer matrices\<close>

text \<open>Vectors and matrices are given by lists of integers, in the coordinates of a basis $v_0,\dots,v_{d-1}$ of unit vectors with
Gram matrix $G/g$. A matrix $C/N$ with $C^TGC=N^2G$ is unitary for this inner product.\<close>

definition dot :: "int list \<Rightarrow> int list \<Rightarrow> int" where "dot r c = sum_list (map2 (*) r c)"
definition app :: "int list list \<Rightarrow> int list \<Rightarrow> int list" where "app M c = map (\<lambda>r. dot r c) M"
definition column :: "int list list \<Rightarrow> nat \<Rightarrow> int list" where "column M j = map (\<lambda>r. r ! j) M"
definition transposed :: "nat \<Rightarrow> int list list \<Rightarrow> int list list" where "transposed d M = map (column M) [0..<d]"
definition product :: "nat \<Rightarrow> int list list \<Rightarrow> int list list \<Rightarrow> int list list" where
  "product d A B = map (\<lambda>r. map (\<lambda>j. dot r (column B j)) [0..<d]) A"
definition square :: "nat \<Rightarrow> int list list \<Rightarrow> bool" where "square d M \<longleftrightarrow> length M = d \<and> (\<forall>r\<in>set M. length r = d)"

definition gram_certificate :: "nat \<Rightarrow> int \<Rightarrow> int list list \<Rightarrow> int \<Rightarrow> int list list \<Rightarrow> bool" where
  "gram_certificate d g G q P \<longleftrightarrow> 0 < d \<and> 0 < g \<and> q \<noteq> 0 \<and> square d G \<and> square d P \<and> transposed d G = G \<and>
    (\<forall>i\<in>set [0..<d]. G ! i ! i = g \<and> sum_list (map (\<lambda>j. if j = i then 0 else \<bar>G ! i ! j\<bar>) [0..<d]) \<le> g) \<and>
    product d P G = map (\<lambda>i. map (\<lambda>j. if i = j then q else 0) [0..<d]) [0..<d]"

definition orbit_certificate :: "nat \<Rightarrow> int list list \<Rightarrow> int \<Rightarrow> int list list \<Rightarrow> nat \<Rightarrow> int list list \<Rightarrow> bool list \<Rightarrow> bool" where
  "orbit_certificate d G N C n U m \<longleftrightarrow> N \<noteq> 0 \<and> square d C \<and> product d (transposed d C) (product d G C) = map (map ((*) (N * N))) G \<and>
    0 < n \<and> (\<forall>i\<in>set [0..<n]. length (U ! i) = d \<and> m ! i = (dot (G ! 0) (U ! i) \<noteq> 0)) \<and>
    U ! 0 = map (\<lambda>j. if j = 0 then 1 else 0) [0..<d] \<and> (\<forall>i\<in>set [0..<n - 1]. app C (U ! i) = U ! Suc i)"

fun all_edge_sets :: "((nat \<times> nat) list \<Rightarrow> bool) \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool" where
  "all_edge_sets Q m E 0 = True"
| "all_edge_sets Q m E (Suc k) = (Q E \<and> all_edge_sets Q m (next_edges m E) k)"

lemma all_edge_sets: "all_edge_sets Q m (edges m j) n \<Longrightarrow> k < n \<Longrightarrow> Q (edges m (j + k))"
proof (induction n arbitrary: j k)
  case (Suc n)
  show ?case
  proof (cases k)
    case 0 thus ?thesis using Suc.prems by simp
  next
    case (Suc k')
    have "all_edge_sets Q m (edges m (Suc j)) n" using Suc.prems(1) by simp
    from Suc.IH[OF this, of k'] show ?thesis using Suc.prems(2) \<open>k = Suc k'\<close> by simp
  qed
qed simp

definition combination_certificate :: "nat \<Rightarrow> nat \<Rightarrow> int list list \<Rightarrow> int list list \<Rightarrow> bool list \<Rightarrow> (int \<times> (nat \<times> int) list) list \<Rightarrow> bool" where
  "combination_certificate d n U V m R \<longleftrightarrow> (\<forall>i\<in>set [0..<n - 1]. fst (R ! i) \<noteq> 0 \<and>
      (\<forall>x\<in>set [0..<d]. fst (R ! i) * V ! i ! x = sum_list (map (\<lambda>(a, r). r * U ! a ! x) (snd (R ! i))))) \<and>
    all_edge_sets (\<lambda>E. \<forall>(i, j)\<in>set E. (j, i) \<in> set E \<and> (\<forall>(a, r)\<in>set (snd (R ! i)). (a, j) \<in> set E)) m [] n"

definition pairing :: "(nat \<times> nat \<times> int) list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int" where
  "pairing Y c c' = sum_list (map (\<lambda>(a, b, y). y * c ! a * c' ! b) Y)"

definition difference_certificate ::
  "nat \<Rightarrow> int list list \<Rightarrow> nat \<Rightarrow> int list list \<Rightarrow> int list list \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "difference_certificate d P n U V m Y z \<longleftrightarrow> (\<forall>(a, b, y)\<in>set Y. a < d \<and> b < d) \<and> sum_list (map (\<lambda>(a, b, y). y * P ! a ! b) Y) = 0 \<and>
    (let E = edges m n in z \<in> set E \<and> pairing Y (V ! fst z) (V ! snd z) \<noteq> 0 \<and> (\<forall>(i, j)\<in>set E. pairing Y (U ! i) (U ! j) = 0))"

definition list_vector :: "('d::finite \<Rightarrow> nat) \<Rightarrow> int list \<Rightarrow> complex ^ 'd" where "list_vector h c = (\<chi> x. of_int (c ! h x))"
definition list_matrix :: "('d::finite \<Rightarrow> nat) \<Rightarrow> int list list \<Rightarrow> complex ^ 'd ^ 'd" where "list_matrix h M = (\<chi> x y. of_int (M ! h x ! h y))"

lemma dot_sum: "length r = d \<Longrightarrow> length c = d \<Longrightarrow> dot r c = (\<Sum>i<d. r ! i * c ! i)"
  by (simp add: dot_def sum_list_sum_nth atLeast0LessThan)

lemma square_row: "square d M \<Longrightarrow> i < d \<Longrightarrow> length (M ! i) = d" "square d M \<Longrightarrow> length M = d"
  by (auto simp: square_def)

lemma list_translation:
  fixes h :: "'d::finite \<Rightarrow> nat"
  assumes h: "bij_betw h UNIV {..<d}"
  shows index_bound: "h x < d"
    and index_sum: "\<And>f :: nat \<Rightarrow> 'a::comm_monoid_add. (\<Sum>x\<in>UNIV. f (h x)) = (\<Sum>i<d. f i)"
    and list_matrix_vector: "square d M \<Longrightarrow> length c = d \<Longrightarrow> list_matrix h M *v list_vector h c = list_vector h (app M c)"
    and list_matrix_product: "square d A \<Longrightarrow> square d B \<Longrightarrow> list_matrix h A ** list_matrix h B = list_matrix h (product d A B)"
    and list_matrix_adj: "square d A \<Longrightarrow> adj (list_matrix h A) = list_matrix h (transposed d A)"
proof -
  show hd: "h x < d" for x using h by (auto simp: bij_betw_def)
  show "(\<Sum>x\<in>UNIV. f (h x)) = (\<Sum>i<d. f i)" for f :: "nat \<Rightarrow> 'a::comm_monoid_add" by (rule sum.reindex_bij_betw[OF h])
  have hs: "(\<Sum>x\<in>UNIV. f (h x)) = (\<Sum>i<d. f i)" for f :: "nat \<Rightarrow> complex" by (rule sum.reindex_bij_betw[OF h])
  show "list_matrix h M *v list_vector h c = list_vector h (app M c)" if "square d M" "length c = d" for M c
    unfolding vec_eq_iff
  proof
    fix x
    have "(list_matrix h M *v list_vector h c) $ x = (\<Sum>y\<in>UNIV. of_int (M ! h x ! h y * c ! h y))"
      by (simp add: matrix_vector_mult_def list_matrix_def list_vector_def)
    also have "\<dots> = of_int (dot (M ! h x) c)" unfolding hs[where f = "\<lambda>i. of_int (M ! h x ! i * c ! i)"]
      using that square_row[OF that(1)] hd by (simp add: dot_sum)
    finally show "(list_matrix h M *v list_vector h c) $ x = list_vector h (app M c) $ x"
      using square_row(2)[OF that(1)] hd by (simp add: list_vector_def app_def)
  qed
  show "list_matrix h A ** list_matrix h B = list_matrix h (product d A B)" if "square d A" "square d B" for A B
    unfolding vec_eq_iff
  proof (intro allI)
    fix x y
    have "(list_matrix h A ** list_matrix h B) $ x $ y = (\<Sum>z\<in>UNIV. of_int (A ! h x ! h z * B ! h z ! h y))"
      by (simp add: matrix_matrix_mult_def list_matrix_def)
    also have "\<dots> = of_int (\<Sum>i<d. A ! h x ! i * B ! i ! h y)" unfolding hs[where f = "\<lambda>i. of_int (A ! h x ! i * B ! i ! h y)"] by simp
    also have "(\<Sum>i<d. A ! h x ! i * B ! i ! h y) = dot (A ! h x) (column B (h y))"
      using square_row[OF that(1)] square_row[OF that(2)] hd by (simp add: dot_sum[where d = d] column_def)
    finally show "(list_matrix h A ** list_matrix h B) $ x $ y = list_matrix h (product d A B) $ x $ y"
      using square_row(2)[OF that(1)] hd by (simp add: list_matrix_def product_def)
  qed
  show "adj (list_matrix h A) = list_matrix h (transposed d A)" if "square d A" for A
    using square_row[OF that] hd by (simp add: adj_def list_matrix_def transposed_def column_def vec_eq_iff)
qed

lemma dominant_is_positive:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  assumes M: "adj M = M" and d: "\<And>x. (\<Sum>y\<in>UNIV - {x}. cmod (M $ x $ y)) \<le> Re (M $ x $ x)"
  shows "positive_matrix M"
  unfolding positive_matrix_def
proof (intro conjI allI)
  show "adj M = M" by (rule M)
  fix v :: "complex ^ 'd"
  let ?a = "\<lambda>x y. cmod (M $ x $ y)" and ?s = "\<lambda>x. (cmod (v $ x))\<^sup>2"
  have sym: "?a x y = ?a y x" for x y
  proof -
    have "M $ x $ y = cnj (M $ y $ x)" using arg_cong[OF M, of "\<lambda>M. M $ x $ y"] by (simp add: adj_def)
    thus ?thesis by simp
  qed
  have diag: "M $ x $ x = of_real (Re (M $ x $ x))" for x
  proof -
    have "M $ x $ x = cnj (M $ x $ x)" using arg_cong[OF M, of "\<lambda>M. M $ x $ x"] by (simp add: adj_def)
    thus ?thesis by (metis complex_cnj_cancel_iff Reals_cnj_iff of_real_Re)
  qed
  have form: "Re (cinner v (M *v v)) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. Re (cnj (v $ x) * M $ x $ y * v $ y))"
    by (simp add: cinner_def matrix_vector_mult_def sum_distrib_left mult.assoc)
  have off: "- (?a x y * (?s x + ?s y) / 2) \<le> Re (cnj (v $ x) * M $ x $ y * v $ y)" for x y
  proof -
    have "0 \<le> (cmod (v $ x) - cmod (v $ y))\<^sup>2" by simp
    hence "cmod (v $ x) * cmod (v $ y) \<le> (?s x + ?s y) / 2" by (simp add: power2_diff)
    hence "?a x y * (cmod (v $ x) * cmod (v $ y)) \<le> ?a x y * ((?s x + ?s y) / 2)" by (rule mult_left_mono) simp
    moreover have "- cmod (cnj (v $ x) * M $ x $ y * v $ y) \<le> Re (cnj (v $ x) * M $ x $ y * v $ y)"
      using abs_Re_le_cmod[of "cnj (v $ x) * M $ x $ y * v $ y"] by linarith
    moreover have "cmod (cnj (v $ x) * M $ x $ y * v $ y) = ?a x y * (cmod (v $ x) * cmod (v $ y))" by (simp add: norm_mult)
    ultimately show ?thesis by linarith
  qed
  have on: "Re (cnj (v $ x) * M $ x $ x * v $ x) = Re (M $ x $ x) * ?s x" for x
    by (subst diag, simp add: cmod_power2) (simp add: power2_eq_square algebra_simps)
  have pick: "(\<Sum>y\<in>UNIV. if y = x then 0 else f y) = (\<Sum>y\<in>UNIV - {x}. f y)" for f :: "'d \<Rightarrow> real" and x
    by (rule sum.mono_neutral_cong_right) auto
  have row: "(\<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * ?s x) \<le> Re (M $ x $ x) * ?s x" for x
    unfolding pick sum_distrib_right[symmetric] by (rule mult_right_mono[OF d]) simp
  have swap: "(\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * ?s y) = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * ?s x)"
    by (subst sum.swap) (intro sum.cong refl, auto simp: sym)
  have half: "(\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * (?s x + ?s y) / 2)
      = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * ?s x)" (is "?L = ?R")
  proof -
    have "?L = (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. ((if y = x then 0 else ?a x y * ?s x) + (if y = x then 0 else ?a x y * ?s y)) / 2)"
      by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (?R + (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * ?s y)) / 2"
      by (simp only: sum.distrib sum_divide_distrib[symmetric])
    finally show ?thesis unfolding swap by simp
  qed
  have "0 \<le> (\<Sum>x\<in>UNIV. Re (M $ x $ x) * ?s x) - ?R" using sum_mono[where K = UNIV, OF row] by simp
  also have "\<dots> = (\<Sum>x\<in>UNIV. Re (M $ x $ x) * ?s x - (\<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * (?s x + ?s y) / 2))"
    unfolding half[symmetric] by (simp add: sum_subtractf)
  also have "\<dots> \<le> (\<Sum>x\<in>UNIV. \<Sum>y\<in>UNIV. Re (cnj (v $ x) * M $ x $ y * v $ y))"
  proof (rule sum_mono)
    fix x
    have "(\<Sum>y\<in>UNIV. Re (cnj (v $ x) * M $ x $ y * v $ y)) = Re (M $ x $ x) * ?s x + (\<Sum>y\<in>UNIV - {x}. Re (cnj (v $ x) * M $ x $ y * v $ y))"
      unfolding on[symmetric] by (rule sum.remove) simp_all
    moreover have "- (\<Sum>y\<in>UNIV - {x}. ?a x y * (?s x + ?s y) / 2) \<le> (\<Sum>y\<in>UNIV - {x}. Re (cnj (v $ x) * M $ x $ y * v $ y))"
      unfolding sum_negf[symmetric] by (rule sum_mono) (rule off)
    ultimately show "Re (M $ x $ x) * ?s x - (\<Sum>y\<in>UNIV. if y = x then 0 else ?a x y * (?s x + ?s y) / 2)
      \<le> (\<Sum>y\<in>UNIV. Re (cnj (v $ x) * M $ x $ y * v $ y))" unfolding pick by linarith
  qed
  finally show "0 \<le> Re (cinner v (M *v v))" unfolding form .
qed

end

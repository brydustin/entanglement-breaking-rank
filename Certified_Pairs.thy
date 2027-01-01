theory Certified_Pairs
  imports Integer_Certificates
begin

section \<open>A certificate gives two channels that differ late\<close>

lemma mscale_of_int_list: "mscale (of_int c) (list_matrix h M) = list_matrix h (map (map ((*) c)) M)"
  if "square d M" "\<And>x. h x < d" for h :: "'d::finite \<Rightarrow> nat"
  using square_row[OF that(1)] that(2) by (simp add: list_matrix_def vec_eq_iff)

lemma matrix_mscale: "mscale c A *v v = c *s (A *v v)" for A :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)

lemma gram_basis:
  fixes h :: "'d::finite \<Rightarrow> nat"
  assumes h: "bij_betw h UNIV {..<d}" and G: "gram_certificate d g G q P"
  obtains B L :: "complex ^ 'd ^ 'd" where "adj B ** B = mscale (1 / of_int g) (list_matrix h G)" "L ** B = mat 1" "B ** L = mat 1"
    "L ** adj L = mscale (of_int g / of_int q) (list_matrix h P)"
proof -
  note hd = index_bound[OF h]
  have g: "0 < g" "q \<noteq> 0" and sq: "square d G" "square d P" and sym: "transposed d G = G"
    and diag: "\<And>i. i < d \<Longrightarrow> G ! i ! i = g" and dom: "\<And>i. i < d \<Longrightarrow> sum_list (map (\<lambda>j. if j = i then 0 else \<bar>G ! i ! j\<bar>) [0..<d]) \<le> g"
    and PG: "product d P G = map (\<lambda>i. map (\<lambda>j. if i = j then q else 0) [0..<d]) [0..<d]"
    using G by (auto simp: gram_certificate_def)
  let ?G = "list_matrix h G" and ?P = "list_matrix h P"
  have inj: "h x = h y \<longleftrightarrow> x = y" for x y using h by (auto simp: bij_betw_def inj_on_def)
  have "positive_matrix ?G"
  proof (rule dominant_is_positive)
    show "adj ?G = ?G" using list_matrix_adj[OF h sq(1)] sym by simp
    fix x
    have "(\<Sum>y\<in>UNIV - {x}. cmod (?G $ x $ y)) = (\<Sum>y\<in>UNIV. if h y = h x then 0 else real_of_int \<bar>G ! h x ! h y\<bar>)"
      by (rule sum.mono_neutral_cong_left) (auto simp: inj list_matrix_def)
    also have "\<dots> = (\<Sum>i<d. if i = h x then 0 else real_of_int \<bar>G ! h x ! i\<bar>)" by (rule index_sum[OF h])
    also have "\<dots> = real_of_int (\<Sum>i<d. if i = h x then 0 else \<bar>G ! h x ! i\<bar>)" unfolding of_int_sum by (rule sum.cong) auto
    also have "(\<Sum>i<d. if i = h x then 0 else \<bar>G ! h x ! i\<bar>) = sum_list (map (\<lambda>j. if j = h x then 0 else \<bar>G ! h x ! j\<bar>) [0..<d])"
      by (simp add: sum_list_distinct_conv_sum_set atLeast0LessThan)
    also have "real_of_int \<dots> \<le> real_of_int g" using dom[OF hd] by (simp only: of_int_le_iff)
    finally show "(\<Sum>y\<in>UNIV - {x}. cmod (?G $ x $ y)) \<le> Re (?G $ x $ x)" using diag[OF hd] by (simp add: list_matrix_def)
  qed
  then obtain B0 :: "complex ^ 'd ^ 'd" where B0: "?G = adj B0 ** B0" using positive_factorization by blast
  define s :: complex where "s = of_real (1 / sqrt (real_of_int g))"
  have "(1 / sqrt (real_of_int g)) * (1 / sqrt (real_of_int g)) = 1 / real_of_int g" using g(1) by (simp add: field_simps)
  hence s: "cnj s * s = 1 / of_int g" unfolding s_def complex_cnj_complex_of_real of_real_mult[symmetric] by (simp only:) simp
  define B where "B = mscale s B0"
  have scales: "mscale a (mscale b X) = mscale (a * b) X" for a b and X :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff mult.assoc)
  have BB: "adj B ** B = mscale (1 / of_int g) ?G" unfolding B_def mult_mscale scales B0[symmetric] using s by (simp only: mult.commute)
  define L where "L = mscale (of_int g / of_int q) (?P ** adj B)"
  have "?P ** ?G = list_matrix h (product d P G)" by (rule list_matrix_product[OF h sq(2) sq(1)])
  also have "\<dots> = mscale (of_int q) (mat 1)" unfolding PG using hd by (simp add: list_matrix_def vec_eq_iff mat_def inj)
  finally have PG': "?P ** ?G = mscale (of_int q) (mat 1)" .
  have "L ** B = mscale (of_int g / of_int q) (?P ** (adj B ** B))" unfolding L_def mult_mscale by (simp only: matrix_mul_assoc)
  also have "\<dots> = mscale (of_int g / of_int q * (1 / of_int g) * of_int q) (mat 1)" unfolding BB mult_mscale PG' scales by (simp only: mult.assoc)
  finally have LB: "L ** B = mat 1" using g by (simp add: vec_eq_iff)
  hence BL: "B ** L = mat 1" by (simp only: matrix_left_right_inverse)
  have "L ** adj L = mscale (of_int g / of_int q) (?P ** (adj B ** adj L))" by (subst (1) L_def) (simp only: mult_mscale matrix_mul_assoc)
  also have "adj B ** adj L = mat 1" using arg_cong[OF LB, of adj] by (simp add: adj_mult)
  finally show ?thesis using that BB LB BL by simp
qed

lemma orbit_from_certificate:
  fixes h :: "'d::finite \<Rightarrow> nat" and B L :: "complex ^ 'd ^ 'd"
  assumes h: "bij_betw h UNIV {..<d}" and G: "gram_certificate d g G q P" and U: "orbit_certificate d G N C n U m"
    and B: "adj B ** B = mscale (1 / of_int g) (list_matrix h G)" "L ** B = mat 1" "B ** L = mat 1"
  shows "\<exists>W e. W ** adj W = mat 1 \<and> adj e = e \<and> e ** e = e \<and>
    (\<forall>k\<le>n. power_system (cut_then_rotate W e) k = orbit_space (\<lambda>i. B *v list_vector h (U ! i)) (set (edges m k)))"
proof -
  note hd = index_bound[OF h]
  have g: "0 < g" "0 < d" and sG: "square d G" and sym: "transposed d G = G" and diag: "\<And>i. i < d \<Longrightarrow> G ! i ! i = g"
    using G by (auto simp: gram_certificate_def)
  have N: "N \<noteq> 0" and sC: "square d C" and CGC: "product d (transposed d C) (product d G C) = map (map ((*) (N * N))) G" and n: "0 < n"
    and len: "\<And>i. i < n \<Longrightarrow> length (U ! i) = d" and m: "\<And>i. i < n \<Longrightarrow> m ! i = (dot (G ! 0) (U ! i) \<noteq> 0)"
    and U0: "U ! 0 = map (\<lambda>j. if j = 0 then 1 else 0) [0..<d]" and step: "\<And>i. Suc i < n \<Longrightarrow> app C (U ! i) = U ! Suc i"
    using U by (auto simp: orbit_certificate_def)
  let ?G = "list_matrix h G" and ?C = "list_matrix h C" and ?v = "\<lambda>i. list_vector h (U ! i)"
  define u where "u i = B *v ?v i" for i
  define W where "W = mscale (1 / of_int N) (B ** ?C ** L)"
  have scales: "mscale a (mscale b X) = mscale (a * b) X" for a b and X :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff mult.assoc)
  have sq: "square d (product d G C)" "square d (transposed d C)" using sG sC by (auto simp: square_def product_def transposed_def column_def)
  have "adj ?C ** (?G ** ?C) = mscale (of_int (N * N)) ?G"
    unfolding list_matrix_product[OF h sG sC] list_matrix_adj[OF h sC] list_matrix_product[OF h sq(2) sq(1)] CGC
    by (rule mscale_of_int_list[OF sG hd, symmetric])
  hence iso: "adj ?C ** (adj B ** B) ** ?C = mscale (of_int (N * N)) (adj B ** B)"
    unfolding B(1) mult_mscale by (simp add: matrix_mul_assoc[symmetric] scales mult.commute)
  have BL': "adj L ** adj B = mat 1" using arg_cong[OF B(3), of adj] by (simp add: adj_mult)
  have "adj W ** W = mscale (1 / of_int N * (1 / of_int N)) (adj L ** (adj ?C ** (adj B ** B) ** ?C) ** L)"
    unfolding W_def mult_mscale scales adj_mult by (simp add: matrix_mul_assoc)
  also have "\<dots> = mscale (1 / of_int N * (1 / of_int N) * of_int (N * N)) ((adj L ** adj B) ** (B ** L))"
    unfolding iso mult_mscale scales by (simp only: matrix_mul_assoc)
  finally have "adj W ** W = mat 1" using N unfolding BL' B(3) by (simp add: vec_eq_iff)
  hence W: "W ** adj W = mat 1" by (simp only: matrix_left_right_inverse)
  have inner: "cinner (u 0) (u i) = of_int (dot (G ! 0) (U ! i)) / of_int g" if i: "i < n" for i
  proof -
    have "cinner (u 0) (u i) = cinner (?v 0) ((adj B ** B) *v ?v i)" unfolding u_def using cinner_adj_left[of "adj B" "?v 0" "B *v ?v i"]
      by (simp add: matrix_vector_mul_assoc)
    also have "\<dots> = 1 / of_int g * cinner (?v 0) (list_vector h (app G (U ! i)))"
      unfolding B(1) matrix_mscale cinner_scale_right list_matrix_vector[OF h sG len[OF i]] ..
    also have "cinner (?v 0) (list_vector h (app G (U ! i))) = (\<Sum>x\<in>UNIV. if h x = 0 then of_int (app G (U ! i) ! h x) else 0)"
      unfolding cinner_def list_vector_def U0 using hd by (intro sum.cong refl) simp
    also have "\<dots> = (\<Sum>j<d. if j = 0 then of_int (app G (U ! i) ! j) else 0)" by (rule index_sum[OF h])
    also have "\<dots> = of_int (dot (G ! 0) (U ! i))" using g(2) square_row(2)[OF sG] by (simp add: sum.delta app_def)
    finally show ?thesis by simp
  qed
  have "dot (G ! 0) (U ! 0) = (\<Sum>j<d. if j = 0 then G ! 0 ! j else 0)"
    by (subst dot_sum[OF square_row(1)[OF sG g(2)] len[OF n]], rule sum.cong) (auto simp: U0)
  also have "\<dots> = g" using g(2) diag[of 0] by (simp add: sum.delta)
  finally have v: "cinner (u 0) (u 0) = 1" using inner[OF n] g(1) by simp
  have st: "\<exists>c. c \<noteq> 0 \<and> u (Suc i) = c *s (W *v u i)" if i: "Suc i < n" for i
  proof -
    have il: "i < n" using i by simp
    have "W *v u i = (1 / of_int N) *s (B *v (?C *v ((L ** B) *v ?v i)))" unfolding W_def u_def matrix_mscale by (simp only: matrix_vector_mul_assoc matrix_mul_assoc)
    also have "\<dots> = (1 / of_int N) *s u (Suc i)" unfolding B(2) matrix_vector_mul_lid list_matrix_vector[OF h sC len[OF il]] step[OF i] u_def ..
    finally have "u (Suc i) = of_int N *s (W *v u i)" using N by (simp add: vec_eq_iff)
    thus ?thesis using N by (intro exI[of _ "of_int N"]) simp
  qed
  have mm: "m ! i \<longleftrightarrow> cinner (u 0) (u i) \<noteq> 0" if "i < n" for i using m[OF that] inner[OF that] g(1) by simp
  define e where "e = outer (u 0) (u 0)"
  have e: "adj e = e" "e ** e = e" using v by (simp_all add: e_def adj_outer outer_mult_outer vec_eq_iff)
  have "power_system (cut_then_rotate W e) k = orbit_space u (set (edges m k))" if "k \<le> n" for k
    unfolding e_def by (rule orbit_system[OF W v refl st mm that])
  thus ?thesis using W e unfolding u_def[abs_def] by blast
qed

lemma combination_gives_subset:
  fixes h :: "'d::finite \<Rightarrow> nat" and B :: "complex ^ 'd ^ 'd"
  assumes h: "bij_betw h UNIV {..<d}" and R: "combination_certificate d n U V m R" and k: "k < n"
  shows "orbit_space (\<lambda>i. B *v list_vector h (V ! i)) (set (edges m k)) \<subseteq> orbit_space (\<lambda>i. B *v list_vector h (U ! i)) (set (edges m k))"
proof (rule orbit_space_subset)
  let ?E = "set (edges m k)" and ?u = "\<lambda>i. B *v list_vector h (U ! i)" and ?w = "\<lambda>i. B *v list_vector h (V ! i)"
  have E: "(j, i) \<in> ?E \<and> (\<forall>(a, r)\<in>set (snd (R ! i)). (a, j) \<in> ?E)" if "(i, j) \<in> ?E" for i j
  proof -
    have "all_edge_sets (\<lambda>E. \<forall>(i, j)\<in>set E. (j, i) \<in> set E \<and> (\<forall>(a, r)\<in>set (snd (R ! i)). (a, j) \<in> set E)) m (edges m 0) n"
      using R unfolding combination_certificate_def by simp
    from all_edge_sets[OF this k] that show ?thesis by auto
  qed
  show "(j, i) \<in> ?E" if "(i, j) \<in> ?E" for i j using E[OF that] by blast
  fix i j assume ij: "(i, j) \<in> ?E"
  have i: "i < n - 1" using edges_bound[OF ij] k by linarith
  let ?t = "fst (R ! i)" and ?r = "snd (R ! i)" and ?S = "vec.span (?u ` {a. \<forall>j. (i, j) \<in> ?E \<longrightarrow> (a, j) \<in> ?E})"
  have t: "?t \<noteq> 0" "\<And>x. x < d \<Longrightarrow> ?t * V ! i ! x = sum_list (map (\<lambda>(a, r). r * U ! a ! x) ?r)"
    using R i by (auto simp: combination_certificate_def)
  have sum: "B *v list_vector h (V ! i) = (1 / of_int ?t) *s sum_list (map (\<lambda>(a, r). of_int r *s ?u a) ?r)"
  proof -
    have "sum_list (map (\<lambda>(a, r). of_int r *s ?u a) rs) = B *v (\<chi> x. of_int (sum_list (map (\<lambda>(a, r). r * U ! a ! h x) rs)))" for rs
    proof (induction rs)
      case Nil show ?case by (simp add: matrix_vector_mult_def vec_eq_iff)
    next
      case (Cons p rs)
      obtain a r where p: "p = (a, r)" by (cases p)
      have "of_int r *s ?u a = B *v (of_int r *s list_vector h (U ! a))" by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)
      hence "sum_list (map (\<lambda>(a, r). of_int r *s ?u a) (p # rs))
          = B *v (of_int r *s list_vector h (U ! a) + (\<chi> x. of_int (sum_list (map (\<lambda>(a, r). r * U ! a ! h x) rs))))"
        using Cons p by (simp add: matrix_vector_right_distrib)
      also have "of_int r *s list_vector h (U ! a) + (\<chi> x. of_int (sum_list (map (\<lambda>(a, r). r * U ! a ! h x) rs)))
          = (\<chi> x. of_int (sum_list (map (\<lambda>(a, r). r * U ! a ! h x) (p # rs))))" by (simp add: p list_vector_def vec_eq_iff)
      finally show ?case .
    qed
    moreover have "(\<chi> x. of_int (sum_list (map (\<lambda>(a, r). r * U ! a ! h x) ?r)) :: complex ^ 'd) = of_int ?t *s list_vector h (V ! i)"
      using t(2)[OF index_bound[OF h], symmetric] by (simp add: list_vector_def vec_eq_iff)
    ultimately show ?thesis using t(1) by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)
  qed
  have "sum_list (map (\<lambda>(a, r). of_int r *s ?u a) rs) \<in> ?S" if "set rs \<subseteq> set ?r" for rs
    using that
  proof (induction rs)
    case Nil show ?case by (simp add: vec.span_zero)
  next
    case (Cons p rs)
    obtain a r where p: "p = (a, r)" by (cases p)
    have "(a, j') \<in> ?E" if "(i, j') \<in> ?E" for j' using E[OF that] Cons.prems p by fastforce
    hence "?u a \<in> ?S" by (intro vec.span_base) blast
    thus ?case using Cons p by (simp add: vec.span_add vec.span_scale)
  qed
  thus "B *v list_vector h (V ! i) \<in> ?S" unfolding sum by (intro vec.span_scale) blast
qed

lemma difference_from_certificate:
  fixes h :: "'d::finite \<Rightarrow> nat" and B L :: "complex ^ 'd ^ 'd"
  assumes h: "bij_betw h UNIV {..<d}" and B: "L ** B = mat 1" "L ** adj L = mscale c (list_matrix h P)"
    and Y: "difference_certificate d P n U V m Y z"
  shows "orbit_space (\<lambda>i. B *v list_vector h (U ! i)) (set (edges m n)) \<noteq> orbit_space (\<lambda>i. B *v list_vector h (V ! i)) (set (edges m n))"
proof -
  have yb: "\<And>a b y. (a, b, y) \<in> set Y \<Longrightarrow> a < d \<and> b < d" and one: "sum_list (map (\<lambda>(a, b, y). y * P ! a ! b) Y) = 0"
    and z: "(fst z, snd z) \<in> set (edges m n)" "pairing Y (V ! fst z) (V ! snd z) \<noteq> 0"
    and zero: "\<And>i j. (i, j) \<in> set (edges m n) \<Longrightarrow> pairing Y (U ! i) (U ! j) = 0"
    using Y by (auto simp: difference_certificate_def Let_def)
  define t where "t = inv h"
  have t: "h (t a) = a" if "a < d" for a unfolding t_def using h that by (intro f_inv_into_f) (auto simp: bij_betw_def)
  define \<phi> where "\<phi> X = sum_list (map (\<lambda>(a, b, y). of_int y * (L ** X ** adj L) $ t a $ t b) Y)" for X :: "complex ^ 'd ^ 'd"
  have add: "\<phi> (X + X') = \<phi> X + \<phi> X'" for X X' unfolding \<phi>_def sum_list_addf[symmetric]
    by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (auto simp: mult_add algebra_simps)
  have sc: "\<phi> (mscale r X) = r * \<phi> X" for r X unfolding \<phi>_def sum_list_const_mult[symmetric]
    by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (auto simp: mult_mscale)
  have sub: "mspace.subspace {X. \<phi> X = 0}"
  proof -
    have "\<phi> 0 = 0" using sc[of 0 0] by (simp add: zero_vec_def[symmetric] vec_eq_iff[symmetric])
    thus ?thesis unfolding mspace.subspace_def by (simp add: add sc)
  qed
  have cast: "sum_list (map (\<lambda>(a, b, y). of_int (f a b y)) Y) = (of_int (sum_list (map (\<lambda>(a, b, y). f a b y) Y)) :: complex)" for f
    by (induction Y) auto
  have "\<phi> (mat 1) = c * sum_list (map (\<lambda>(a, b, y). of_int (y * P ! a ! b)) Y)" unfolding \<phi>_def sum_list_const_mult[symmetric]
    by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (auto simp: B(2) list_matrix_def dest!: yb simp: t)
  hence one': "\<phi> (mat 1) = 0" unfolding cast one by simp
  have out: "\<phi> (outer (B *v list_vector h a) (B *v list_vector h b)) = of_int (pairing Y a b)" for a b
  proof -
    have L: "L *v (B *v x) = x" for x using B(1) by (simp add: matrix_vector_mul_assoc)
    have "outer x y ** adj L = outer x (L *v y)" for x y using arg_cong[OF matrix_outer[of L y x], of adj] by (simp add: adj_mult adj_outer)
    hence "L ** outer (B *v list_vector h a) (B *v list_vector h b) ** adj L = outer (list_vector h a) (list_vector h b)" by (simp add: matrix_outer L)
    hence "\<phi> (outer (B *v list_vector h a) (B *v list_vector h b)) = sum_list (map (\<lambda>(i, j, y). of_int (y * a ! i * b ! j)) Y)"
      unfolding \<phi>_def by (intro arg_cong[where f = sum_list] map_cong[OF refl]) (auto simp: outer_def list_vector_def dest!: yb simp: t)
    thus ?thesis unfolding cast pairing_def .
  qed
  let ?u = "\<lambda>i. B *v list_vector h (U ! i)" and ?w = "\<lambda>i. B *v list_vector h (V ! i)"
  have "orbit_space ?u (set (edges m n)) \<subseteq> {X. \<phi> X = 0}" unfolding orbit_space_def
    by (rule mspace.span_minimal[OF _ sub]) (auto simp: one' out zero)
  moreover have "outer (?w (fst z)) (?w (snd z)) \<in> orbit_space ?w (set (edges m n))" by (rule orbit_space_outer[OF z(1)])
  moreover have "\<phi> (outer (?w (fst z)) (?w (snd z))) \<noteq> 0" unfolding out using z(2) by simp
  ultimately show ?thesis by blast
qed

theorem certified_pair:
  assumes d: "CARD('d::finite) = d" and G: "gram_certificate d g G q P"
    and U: "orbit_certificate d G N C n U m" and V: "orbit_certificate d G N' C' n V m"
    and R: "combination_certificate d n U V m R" "combination_certificate d n V U m R'" and Y: "difference_certificate d P n U V m Y z"
  shows "\<exists>(A :: bool \<Rightarrow> complex ^ 'd ^ 'd) (B :: bool \<Rightarrow> complex ^ 'd ^ 'd). channel A \<and> unital A \<and> channel B \<and> unital B \<and>
    (\<forall>k<n. power_system A k = power_system B k) \<and> power_system A n \<noteq> power_system B n"
proof -
  obtain h :: "'d \<Rightarrow> nat" where h: "bij_betw h UNIV {..<d}"
    using finite_same_card_bij[of "UNIV :: 'd set" "{..<d}"] d by auto
  obtain B L :: "complex ^ 'd ^ 'd" where B: "adj B ** B = mscale (1 / of_int g) (list_matrix h G)" "L ** B = mat 1" "B ** L = mat 1"
    "L ** adj L = mscale (of_int g / of_int q) (list_matrix h P)" by (rule gram_basis[OF h G])
  obtain W e where W: "W ** adj W = mat 1" "adj e = e" "e ** e = e"
    "\<forall>k\<le>n. power_system (cut_then_rotate W e) k = orbit_space (\<lambda>i. B *v list_vector h (U ! i)) (set (edges m k))"
    using orbit_from_certificate[OF h G U B(1-3)] by blast
  obtain W' e' where W': "W' ** adj W' = mat 1" "adj e' = e'" "e' ** e' = e'"
    "\<forall>k\<le>n. power_system (cut_then_rotate W' e') k = orbit_space (\<lambda>i. B *v list_vector h (V ! i)) (set (edges m k))"
    using orbit_from_certificate[OF h G V B(1-3)] by blast
  have "power_system (cut_then_rotate W e) k = power_system (cut_then_rotate W' e') k" if "k < n" for k
    unfolding W(4)[rule_format, OF less_imp_le[OF that]] W'(4)[rule_format, OF less_imp_le[OF that]]
    by (rule subset_antisym[OF combination_gives_subset[OF h R(2) that] combination_gives_subset[OF h R(1) that]])
  hence same: "\<forall>k<n. power_system (cut_then_rotate W e) k = power_system (cut_then_rotate W' e') k" by blast
  have diff: "power_system (cut_then_rotate W e) n \<noteq> power_system (cut_then_rotate W' e') n"
    unfolding W(4)[rule_format, OF order_refl] W'(4)[rule_format, OF order_refl] by (rule difference_from_certificate[OF h B(2) B(4) Y])
  show ?thesis
    by (intro exI[of _ "cut_then_rotate W e"] exI[of _ "cut_then_rotate W' e'"] conjI cut_then_rotate_channel[OF W(1-3)]
      cut_then_rotate_channel[OF W'(1-3)] same diff)
qed

end

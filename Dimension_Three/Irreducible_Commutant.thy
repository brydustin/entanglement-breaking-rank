theory Irreducible_Commutant
  imports Protected_Planes
begin

section \<open>Families with equal outer differences\<close>

lemma first_system_products: "M \<in> kraus_space A \<Longrightarrow> N \<in> kraus_space A \<Longrightarrow> adj M ** N \<in> power_system A 1"
  unfolding power_system_Suc_generated_one[of A, folded One_nat_def]
  by (rule products_in_span[where G = "range A"]) (auto simp: kraus_space_def intro!: mspace.span_base)

lemma commutant_first_system: "C \<in> commutant (power_system A 1) \<longleftrightarrow> (\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. C ** (adj M ** N) = (adj M ** N) ** C)"
proof
  assume "C \<in> commutant (power_system A 1)"
  thus "\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. C ** (adj M ** N) = (adj M ** N) ** C"
    using first_system_products unfolding commutant_def by blast
next
  assume h: "\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. C ** (adj M ** N) = (adj M ** N) ** C"
  have "mspace.span {adj (A i) ** mat 1 ** A j |i j. True} \<subseteq> {X. C ** X = X ** C}"
    by (rule mspace.span_minimal) (use h kraus_in_space in \<open>auto simp: mspace.subspace_def mult_add mult_mscale\<close>)
  thus "C \<in> commutant (power_system A 1)" unfolding power_system_Suc_generated_one[of A, folded One_nat_def] commutant_def by blast
qed

lemma irreducible_commutant:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes n: "\<not> reducible A" and C: "C \<in> commutant (power_system A 1)"
  shows "\<exists>c. C = mscale c (mat 1)"
proof (rule ccontr)
  assume no: "\<not> ?thesis"
  let ?T = "commutant (power_system A 1)"
  have alg: "matrix_algebra ?T" by (rule commutant_algebra)
  have star: "star_closed ?T" by (rule commutant_star) (simp add: star_closed_def power_system_adj)
  have "\<not> ?T \<subseteq> mspace.span {mat 1}" using C no by (auto simp: mspace.span_singleton)
  then obtain H where H: "H \<in> ?T" "adj H = H" "H \<notin> mspace.span {mat 1}"
    using hermitian_element[OF _ _ mspace.subspace_span, of ?T "{mat 1}"] alg star unfolding matrix_algebra_def star_closed_def by blast
  obtain U :: "complex ^ 3 ^ 3" and l :: "3 \<Rightarrow> real" where U: "adj U ** U = mat 1" and HU: "H = diagonal_in U (\<lambda>i. of_real (l i))"
    using spectral_form[OF H(2)] by blast
  have "\<not> (l 1 = l 2 \<and> l 2 = l 3)"
  proof
    assume "l 1 = l 2 \<and> l 2 = l 3"
    hence "l i = l 1" for i using exhaust_3[of i] by auto
    hence "(\<lambda>i. complex_of_real (l i)) = (\<lambda>i. of_real (l 1) * 1)" by auto
    hence "H = mscale (of_real (l 1)) (mat 1)" unfolding HU by (simp only: diagonal_in_algebra(2,4)[OF U, symmetric])
    thus False using H(3) by (simp add: mspace.span_scale mspace.span_base)
  qed
  hence "\<exists>i. \<forall>j. j \<noteq> i \<longrightarrow> l j \<noteq> l i"
  proof (cases "l 1 = l 2")
    case True thus ?thesis using \<open>\<not> (l 1 = l 2 \<and> l 2 = l 3)\<close> by (intro exI[of _ 3]) (use exhaust_3 in metis)
  next
    case False
    show ?thesis
    proof (cases "l 1 = l 3")
      case True thus ?thesis using False by (intro exI[of _ 2]) (use exhaust_3 in metis)
    next
      case F: False thus ?thesis using False by (intro exI[of _ 1]) (use exhaust_3 in metis)
    qed
  qed
  then obtain i where i: "\<And>j. j \<noteq> i \<Longrightarrow> l j \<noteq> l i" by blast
  define u where "u = U *v axis i 1"
  have e: "diagonal_in U (\<lambda>j. if complex_of_real (l j) = of_real (l i) then 1 else 0) = outer u u"
  proof -
    have "(\<Sum>j\<in>UNIV. mscale (if complex_of_real (l j) = of_real (l i) then 1 else 0) (outer (U *v axis j 1) (U *v axis j 1)))
      = (\<Sum>j\<in>UNIV. if j = i then outer u u else 0)"
      by (rule sum.cong) (use i in \<open>auto simp: vec_eq_iff u_def\<close>)
    thus ?thesis unfolding diagonal_in_def by simp
  qed
  have E: "outer u u \<in> ?T" using function_in_algebra[OF alg U, of "\<lambda>j. of_real (l j)" "\<lambda>z. if z = of_real (l i) then 1 else 0"] H(1) unfolding HU e by blast
  have uu: "cinner u u = 1" using unitary_columns[OF U, of i i] by (simp add: u_def)
  have "separated A u v" if v: "cinner u v = 0" for v
    unfolding separated_def
  proof (intro ballI)
    fix M N assume MN: "M \<in> kraus_space A" "N \<in> kraus_space A"
    have c: "outer u u ** (adj N ** M) = (adj N ** M) ** outer u u" using E MN unfolding commutant_first_system by blast
    have "(adj N ** M) *v u = ((adj N ** M) ** outer u u) *v u" by (simp add: matrix_vector_mul_assoc[symmetric] cinner_outer uu)
    also have "\<dots> = cinner u ((adj N ** M) *v u) *s u" unfolding c[symmetric] by (simp add: matrix_vector_mul_assoc[symmetric] cinner_outer)
    finally have "cinner ((adj N ** M) *v u) v = 0" using v by (metis cinner_scale_left mult_zero_right)
    thus "cinner (M *v u) (N *v v) = 0" using cinner_adj_left[of N "M *v u" v] by (simp add: matrix_vector_mul_assoc)
  qed
  moreover have "u \<noteq> 0" using uu by auto
  ultimately show False using n unfolding reducible_def by blast
qed

lemma full_family:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3" and x y :: "'i::finite \<Rightarrow> complex ^ 3"
  assumes ch: "channel A" and n: "\<not> reducible A" and d: "\<And>i j. outer (x i) (x j) - outer (y i) (y j) \<in> complement A 1"
    and full: "vec.span (range x) = UNIV"
  shows "\<exists>c. \<forall>i. y i = c *s x i"
proof -
  have "trace (outer (x i) (x j) - outer (y i) (y j)) = 0" for i j by (rule complement_traceless[OF ch d])
  hence "cinner (y j) (y i) = cinner (x j) (x i)" for i j by (simp add: trace_sub trace_outer)
  then obtain U :: "complex ^ 3 ^ 3" where U: "\<And>i. U *v x i = y i" "\<And>u v. cinner (U *v u) (U *v v) = cinner u v"
    using equal_gram_matrices[of y x] full by auto
  have UU: "adj U ** U = mat 1"
  proof (rule matrix_eq[THEN iffD2], rule allI)
    fix v
    have "cinner w ((adj U ** U) *v v - v) = 0" for w
      using U(2)[of w v] cinner_adj_left[of "adj U" w "U *v v"] by (simp add: cinner_diff matrix_vector_mul_assoc)
    from this[of "(adj U ** U) *v v - v"] show "(adj U ** U) *v v = mat 1 *v v" by (simp add: cinner_self_norm)
  qed
  have "U \<in> commutant (power_system A 1)" unfolding commutant_first_system
  proof (intro ballI)
    fix M N assume MN: "M \<in> kraus_space A" "N \<in> kraus_space A"
    let ?s = "adj M ** N"
    have base: "cinner (x j) (?s *v x i) = cinner (y j) (?s *v y i)" for i j
    proof -
      have "trace (N ** (outer (x i) (x j) - outer (y i) (y j)) ** adj M) = 0" using d[of i j] MN unfolding first_complement by blast
      hence "cinner (M *v x j) (N *v x i) = cinner (M *v y j) (N *v y i)" by (simp add: mult_diff sandwich_outer trace_sub trace_outer)
      thus ?thesis using cinner_adj_left[of "adj M" "x j" "N *v x i"] cinner_adj_left[of "adj M" "y j" "N *v y i"] by (simp add: matrix_vector_mul_assoc)
    qed
    define R where "R = ?s - adj U ** ?s ** U"
    have R0: "cinner (x j) (R *v x i) = 0" for i j
      using base[of j i] cinner_adj_left[of "adj U" "x j" "?s *v (U *v x i)"]
      by (simp add: R_def matrix_vector_linear cinner_diff U(1) matrix_vector_mul_assoc[symmetric])
    have R1: "cinner w (R *v x i) = 0" for w i
    proof -
      have "vec.span (range x) \<subseteq> {w. cinner w (R *v x i) = 0}"
        by (rule vec.span_minimal) (auto simp: R0 vec.subspace_def cinner_plus cinner_scale_left)
      thus ?thesis using full by blast
    qed
    have "R *v x i = 0" for i using R1[of "R *v x i" i] by (simp add: cinner_self_norm)
    hence "vec.span (range x) \<subseteq> {w. R *v w = 0}" by (intro vec.span_minimal) (auto simp: vec.subspace_def matrix_vector_linear)
    hence "R *v w = 0" for w using full by blast
    hence "R = 0" by (intro matrix_eq[THEN iffD2]) simp
    hence s: "?s = adj U ** ?s ** U" by (simp add: R_def)
    have "U ** ?s = (U ** adj U) ** ?s ** U" by (subst s) (simp only: matrix_mul_assoc)
    also have "U ** adj U = mat 1" using UU by (simp only: matrix_left_right_inverse)
    finally show "U ** ?s = ?s ** U" by simp
  qed
  then obtain c where "U = mscale c (mat 1)" using irreducible_commutant[OF n] by blast
  hence "y i = c *s x i" for i using U(1)[of i] by (simp add: matrix_vector_linear)
  thus ?thesis by blast
qed

end

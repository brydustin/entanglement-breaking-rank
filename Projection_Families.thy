theory Projection_Families
  imports Double_Commutant
begin

section \<open>Strict chains of matrix algebras\<close>

text \<open>A corner algebra with unit $p$ is a *-algebra of matrices with $pX=X=Xp$ for all its elements.\<close>

definition corner_algebra :: "complex ^ 'd::finite ^ 'd \<Rightarrow> (complex ^ 'd ^ 'd) set \<Rightarrow> bool" where
  "corner_algebra p \<B> \<longleftrightarrow> mspace.subspace \<B> \<and> star_closed \<B> \<and> (\<forall>X\<in>\<B>. \<forall>Y\<in>\<B>. X ** Y \<in> \<B>) \<and> p \<in> \<B> \<and> (\<forall>X\<in>\<B>. p ** X = X \<and> X ** p = X)"

lemma corner_algebraD:
  assumes "corner_algebra p \<B>"
  shows "mspace.subspace \<B>" "\<And>X. X \<in> \<B> \<Longrightarrow> adj X \<in> \<B>" "\<And>X Y. X \<in> \<B> \<Longrightarrow> Y \<in> \<B> \<Longrightarrow> X ** Y \<in> \<B>" "p \<in> \<B>" "\<And>X. X \<in> \<B> \<Longrightarrow> p ** X = X" "\<And>X. X \<in> \<B> \<Longrightarrow> X ** p = X"
  using assms by (auto simp: corner_algebra_def star_closed_def)

lemma corner_unit: "corner_algebra p \<B> \<Longrightarrow> adj p = p \<and> p ** p = p"
  using corner_algebraD[of p \<B>] by (metis adj_adj adj_mult)

subsection \<open>Families of orthogonal projections\<close>

definition projection_family :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> (complex ^ 'd ^ 'd) set \<Rightarrow> bool" where
  "projection_family \<B> P \<longleftrightarrow> finite P \<and> P \<subseteq> \<B> \<and> (\<forall>e\<in>P. e \<noteq> 0 \<and> adj e = e \<and> e ** e = e) \<and> (\<forall>e\<in>P. \<forall>f\<in>P. e \<noteq> f \<longrightarrow> e ** f = 0)"

lemma projection_familyD:
  assumes "projection_family \<B> P"
  shows "finite P" "P \<subseteq> \<B>" "\<And>e. e \<in> P \<Longrightarrow> e \<noteq> 0" "\<And>e. e \<in> P \<Longrightarrow> adj e = e" "\<And>e. e \<in> P \<Longrightarrow> e ** e = e" "\<And>e f. e \<in> P \<Longrightarrow> f \<in> P \<Longrightarrow> e \<noteq> f \<Longrightarrow> e ** f = 0"
  using assms by (auto simp: projection_family_def)

definition range_dim :: "complex ^ 'd::finite ^ 'd \<Rightarrow> nat" where
  "range_dim p = vec.dim (range (\<lambda>v. p *v v))"

lemma card_projection_family:
  assumes P: "projection_family \<B> P" and p: "\<And>X. X \<in> \<B> \<Longrightarrow> p ** X = X"
  shows "card P \<le> range_dim p"
proof -
  note D = projection_familyD[OF P]
  have "\<exists>v. e *v v \<noteq> 0" if "e \<in> P" for e using D(3)[OF that] matrix_eq[of e 0] by auto
  then obtain v where v: "\<And>e. e \<in> P \<Longrightarrow> e *v v e \<noteq> 0" by metis
  define w where "w e = e *v v e" for e
  have w: "w e \<noteq> 0" "e *v w e = w e" if "e \<in> P" for e using v[OF that] D(5)[OF that] by (simp_all add: w_def matrix_vector_mul_assoc)
  have o: "cinner (w e) (w f) = 0" if "e \<in> P" "f \<in> P" "e \<noteq> f" for e f
  proof -
    have "cinner (w e) (w f) = cinner (v e) (e *v (f *v v f))" unfolding w_def using cinner_hermitian[OF D(4)[OF that(1)]] by simp
    thus ?thesis unfolding matrix_vector_mul_assoc D(6)[OF that] by simp
  qed
  have inj: "inj_on w P"
  proof (rule inj_onI)
    fix e f assume ef: "e \<in> P" "f \<in> P" "w e = w f"
    show "e = f"
    proof (rule ccontr)
      assume "e \<noteq> f"
      hence "cinner (w e) (w e) = 0" using o[OF ef(1,2)] ef(3) by simp
      thus False using w(1)[OF ef(1)] by (simp add: cinner_self_zero)
    qed
  qed
  have "vec.independent (w ` P)"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain x where x: "x \<in> w ` P" "x \<in> vec.span (w ` P - {x})" unfolding vec.dependent_def by blast
    then obtain e where e: "e \<in> P" "x = w e" by blast
    have "cinner (mat 1 *v x) x = cinner x (0 :: complex ^ 'a)"
    proof (rule span_pairing[OF x(2)])
      fix y assume "y \<in> w ` P - {x}"
      then obtain f where "f \<in> P" "y = w f" "f \<noteq> e" using e(2) by blast
      thus "cinner (mat 1 *v y) x = cinner y 0" using o[of f e] e by simp
    qed
    hence "cinner x x = 0" by simp
    thus False using w(1)[OF e(1)] e(2) by (simp add: cinner_self_zero)
  qed
  moreover have "w ` P \<subseteq> range (\<lambda>v. p *v v)"
  proof
    fix x assume "x \<in> w ` P"
    then obtain e where e: "e \<in> P" "x = e *v v e" by (auto simp: w_def)
    have "p ** e = e" using p D(2) e(1) by blast
    hence "x = p *v (e *v v e)" unfolding e(2) by (simp add: matrix_vector_mul_assoc)
    thus "x \<in> range (\<lambda>v. p *v v)" by blast
  qed
  ultimately have "card (w ` P) \<le> range_dim p" unfolding range_dim_def by (intro vec.independent_card_le_dim)
  thus ?thesis using card_image[OF inj] by simp
qed

definition projection_number :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> nat" where
  "projection_number \<B> = Max (card ` {P. projection_family \<B> P})"

lemma projection_family_empty: "projection_family \<B> {}"
  by (simp add: projection_family_def)

lemma finite_projection_cards: "finite (card ` {P. projection_family \<B> P})" for \<B> :: "(complex ^ 'd::finite ^ 'd) set"
proof -
  have "card P \<le> range_dim (mat 1 :: complex ^ 'd ^ 'd)" if "projection_family \<B> P" for P using that by (rule card_projection_family) simp
  hence "card ` {P. projection_family \<B> P} \<subseteq> {..range_dim (mat 1 :: complex ^ 'd ^ 'd)}" by blast
  thus ?thesis by (rule finite_subset) simp
qed

lemma card_le_projection_number: "projection_family \<B> P \<Longrightarrow> card P \<le> projection_number \<B>"
  unfolding projection_number_def using finite_projection_cards by (intro Max_ge) auto

lemma largest_family: "\<exists>P. projection_family \<B> P \<and> card P = projection_number \<B>"
proof -
  have "projection_number \<B> \<in> card ` {P. projection_family \<B> P}"
    unfolding projection_number_def using finite_projection_cards projection_family_empty by (intro Max_in) auto
  thus ?thesis by auto
qed

lemma projection_number_mono: "\<B> \<subseteq> \<C> \<Longrightarrow> projection_number \<B> \<le> projection_number \<C>"
proof -
  assume s: "\<B> \<subseteq> \<C>"
  obtain P where "projection_family \<B> P" "card P = projection_number \<B>" using largest_family by blast
  moreover from this have "projection_family \<C> P" using s by (auto simp: projection_family_def)
  ultimately show ?thesis using card_le_projection_number by metis
qed

subsection \<open>Largest families\<close>

lemma spectral_projection:
  fixes \<B> :: "(complex ^ 'd::finite ^ 'd) set"
  assumes S: "mspace.subspace \<B>" and m: "\<And>X Y. X \<in> \<B> \<Longrightarrow> Y \<in> \<B> \<Longrightarrow> X ** Y \<in> \<B>" and x: "x \<in> \<B>" "adj x = x" "x \<noteq> 0"
  shows "\<exists>q \<mu>. q \<in> \<B> \<and> q \<noteq> 0 \<and> adj q = q \<and> q ** q = q \<and> \<mu> \<noteq> 0 \<and> x ** q = mscale \<mu> q \<and> q ** x = mscale \<mu> q"
proof -
  obtain U :: "complex ^ 'd ^ 'd" and l :: "'d \<Rightarrow> real" where U: "adj U ** U = mat 1" and X: "x = diagonal_in U (\<lambda>i. of_real (l i))"
    using spectral_form[OF x(2)] by blast
  note d = diagonal_in_algebra[OF U]
  have "\<exists>i. l i \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "x = mscale 0 (diagonal_in U (\<lambda>i. of_real (l i)))" unfolding X d(4) by simp
    thus False using x(3) by (simp add: vec_eq_iff)
  qed
  then obtain i where i: "l i \<noteq> 0" by blast
  define q where "q = diagonal_in U (\<lambda>j. if complex_of_real (l j) = of_real (l i) then 1 else 0)"
  have xq: "x ** q = mscale (of_real (l i)) q" "q ** x = mscale (of_real (l i)) q"
    unfolding X q_def d(1,4) by (rule arg_cong[of _ _ "diagonal_in U"], auto)+
  define \<C> where "\<C> = {b + mscale c (mat 1) |b c. b \<in> \<B>}"
  have CI: "b + mscale c (mat 1) \<in> \<C>" if "b \<in> \<B>" for b c using that by (auto simp: \<C>_def)
  have "matrix_algebra \<C>"
    unfolding matrix_algebra_def
  proof (intro conjI ballI)
    show "mspace.subspace \<C>"
    proof (rule mspace.subspaceI)
      show "0 \<in> \<C>" using CI[OF mspace.subspace_0[OF S], of 0] by (simp add: vec_eq_iff)
      show "a + b \<in> \<C>" if h: "a \<in> \<C>" "b \<in> \<C>" for a b
      proof -
        obtain s c t d where "a = s + mscale c (mat 1)" "s \<in> \<B>" "b = t + mscale d (mat 1)" "t \<in> \<B>" using h unfolding \<C>_def by blast
        moreover from this have "a + b = (s + t) + mscale (c + d) (mat 1)" by (simp add: vec_eq_iff algebra_simps)
        ultimately show ?thesis using CI mspace.subspace_add[OF S] by metis
      qed
      show "mscale k a \<in> \<C>" if h: "a \<in> \<C>" for k a
      proof -
        obtain s c where "a = s + mscale c (mat 1)" "s \<in> \<B>" using h unfolding \<C>_def by blast
        moreover from this have "mscale k a = mscale k s + mscale (k * c) (mat 1)" by (simp add: vec_eq_iff algebra_simps)
        ultimately show ?thesis using CI mspace.subspace_scale[OF S] by metis
      qed
    qed
    show "mat 1 \<in> \<C>" using CI[OF mspace.subspace_0[OF S], of 1] by (simp add: vec_eq_iff)
    fix a b assume "a \<in> \<C>" "b \<in> \<C>"
    then obtain s c t d where st: "a = s + mscale c (mat 1)" "s \<in> \<B>" "b = t + mscale d (mat 1)" "t \<in> \<B>" unfolding \<C>_def by blast
    have "a ** b = (s ** t + (mscale d s + mscale c t)) + mscale (c * d) (mat 1)"
      unfolding st(1,3) mult_add mult_mscale by (simp add: vec_eq_iff algebra_simps)
    moreover have "s ** t + (mscale d s + mscale c t) \<in> \<B>" using st(2,4) by (intro mspace.subspace_add[OF S] mspace.subspace_scale[OF S] m)
    ultimately show "a ** b \<in> \<C>" using CI by metis
  qed
  moreover have "x \<in> \<C>" using CI[OF x(1), of 0] by (simp add: vec_eq_iff)
  ultimately have "q \<in> \<C>" unfolding q_def X by (intro function_in_algebra[OF _ U, of \<C> "\<lambda>i. of_real (l i)" "\<lambda>z. if z = of_real (l i) then 1 else 0"])
  then obtain b c where b: "q = b + mscale c (mat 1)" "b \<in> \<B>" by (auto simp: \<C>_def)
  have "x ** q = x ** b + mscale c x" unfolding b(1) mult_add mult_mscale by simp
  hence "x ** q \<in> \<B>" using b(2) x(1) m by (simp add: mspace.subspace_add[OF S] mspace.subspace_scale[OF S])
  hence "mscale (1 / of_real (l i)) (x ** q) \<in> \<B>" by (rule mspace.subspace_scale[OF S])
  moreover have "mscale (1 / of_real (l i)) (x ** q) = q" unfolding xq(1) using i by (simp add: vec_eq_iff)
  ultimately have "q \<in> \<B>" by simp
  moreover have "q \<noteq> 0"
  proof
    assume "q = 0"
    hence "q *v (U *v axis i 1) = 0" by simp
    hence "U *v axis i 1 = 0" unfolding q_def diagonal_in_column[OF U] by simp
    thus False using unitary_columns[OF U, of i i] by simp
  qed
  moreover have "adj q = q" "q ** q = q" unfolding q_def d(1,5) by (rule arg_cong[of _ _ "diagonal_in U"], auto)+
  ultimately show ?thesis using xq i by (intro exI[of _ q] exI[of _ "of_real (l i)"]) simp
qed

lemma largest_family_sum:
  assumes B: "corner_algebra p \<B>" and P: "projection_family \<B> P" and c: "card P = projection_number \<B>"
  shows "(\<Sum>e\<in>P. e) = p"
proof (rule ccontr)
  note B' = corner_algebraD[OF B] and D = projection_familyD[OF P]
  assume n: "(\<Sum>e\<in>P. e) \<noteq> p"
  let ?s = "\<Sum>e\<in>P. e" and ?r = "p - (\<Sum>e\<in>P. e)"
  have se: "?s ** f = f" "f ** ?s = f" if f: "f \<in> P" for f
  proof -
    have "?s ** f = (\<Sum>e\<in>P. if e = f then f else 0)" unfolding matrix_sum_mult using D(5,6) f by (intro sum.cong) auto
    thus "?s ** f = f" using f D(1) by simp
    have "f ** ?s = (\<Sum>e\<in>P. if e = f then f else 0)" unfolding matrix_sum_mult using D(5,6) f by (intro sum.cong) auto
    thus "f ** ?s = f" using f D(1) by simp
  qed
  have as: "adj (\<Sum>e\<in>Q. e) = (\<Sum>e\<in>Q. e)" if "Q \<subseteq> P" for Q using finite_subset[OF that D(1)] that
    by (induction Q rule: finite_induct) (simp_all add: adj_add D(4), simp add: adj_def vec_eq_iff)
  have ss: "?s ** ?s = ?s" unfolding matrix_sum_mult(1) by (rule sum.cong) (simp_all add: se)
  have sB: "?s \<in> \<B>" using D(2) by (intro mspace.subspace_sum[OF B'(1)]) auto
  have rf: "?r ** f = 0" "f ** ?r = 0" if "f \<in> P" for f
    using that D(2) B'(5,6) by (auto simp: mult_diff se)
  have "?r \<in> \<B>" using B'(4) sB by (rule mspace.subspace_diff[OF B'(1)])
  moreover have "adj ?r = ?r" using corner_unit[OF B] as[of P] by (simp add: adj_minus)
  moreover have "?r ** ?r = ?r" using corner_unit[OF B] B'(5,6)[OF sB] ss by (simp add: mult_diff)
  moreover have "?r \<noteq> 0" using n by simp
  ultimately have "projection_family \<B> (insert ?r P)" using P rf unfolding projection_family_def by auto
  hence "card (insert ?r P) \<le> card P" using card_le_projection_number c by simp
  moreover have "?r \<notin> P" using rf(1)[of ?r] \<open>?r ** ?r = ?r\<close> \<open>?r \<noteq> 0\<close> by auto
  ultimately show False using D(1) by simp
qed

lemma largest_family_minimal:
  assumes B: "corner_algebra p \<B>" and P: "projection_family \<B> P" and c: "card P = projection_number \<B>" and e: "e \<in> P" and x: "x \<in> \<B>"
  shows "\<exists>a. e ** x ** e = mscale a e"
proof -
  note B' = corner_algebraD[OF B] and D = projection_familyD[OF P]
  note add = mspace.subspace_add[OF B'(1)] and sc = mspace.subspace_scale[OF B'(1)]
  have eB: "e \<in> \<B>" using D(2) e by blast
  have herm: "\<exists>a. y = mscale a e" if y: "y \<in> \<B>" "adj y = y" "e ** y = y" "y ** e = y" for y
  proof (cases "y = 0")
    case True thus ?thesis by (intro exI[of _ 0]) (simp add: vec_eq_iff)
  next
    case False
    obtain q \<mu> where q: "q \<in> \<B>" "q \<noteq> 0" "adj q = q" "q ** q = q" "\<mu> \<noteq> 0" "y ** q = mscale \<mu> q" "q ** y = mscale \<mu> q"
      using spectral_projection[OF B'(1) B'(3) y(1,2) False] by blast
    have "mscale \<mu> (e ** q) = e ** (y ** q)" unfolding q(6) mult_mscale ..
    also have "\<dots> = mscale \<mu> q" unfolding matrix_mul_assoc y(3) by (rule q(6))
    finally have "mscale \<mu> (e ** q) = mscale \<mu> q" .
    hence eq: "e ** q = q" using q(5) by (simp add: vec_eq_iff)
    have qe: "q ** e = q" using arg_cong[OF eq, of adj] by (simp add: adj_mult q(3) D(4)[OF e])
    have "q = e"
    proof (rule ccontr)
      assume ne: "q \<noteq> e"
      let ?P = "insert q (insert (e - q) (P - {e}))"
      have o: "q ** f = 0" "f ** q = 0" "(e - q) ** f = 0" "f ** (e - q) = 0" if f: "f \<in> P - {e}" for f
      proof -
        have ef: "e ** f = 0" "f ** e = 0" using D(6) e f by auto
        have "q ** f = q ** (e ** f)" by (simp only: matrix_mul_assoc qe)
        thus 1: "q ** f = 0" unfolding ef by simp
        have "f ** q = (f ** e) ** q" by (simp only: matrix_mul_assoc[symmetric] eq)
        thus 2: "f ** q = 0" unfolding ef by simp
        show "(e - q) ** f = 0" "f ** (e - q) = 0" using 1 2 ef by (simp_all add: mult_diff)
      qed
      have r: "e - q \<in> \<B>" "adj (e - q) = e - q" "(e - q) ** (e - q) = e - q" "q ** (e - q) = 0" "(e - q) ** q = 0" "e - q \<noteq> 0"
        using mspace.subspace_diff[OF B'(1) eB q(1)] ne by (simp_all add: adj_minus mult_diff eq qe q(3,4) D(4,5)[OF e])
      have "projection_family \<B> ?P" unfolding projection_family_def using D q(1,2,3,4) r o by auto
      hence "card ?P \<le> card P" using card_le_projection_number c by simp
      moreover have "q \<notin> insert (e - q) (P - {e})" using o(1)[of q] r(4) q(2,4) by auto
      moreover have "e - q \<notin> P - {e}" using o(3)[of "e - q"] r(3,6) by auto
      ultimately have "card (P - {e}) + 2 \<le> card P" using D(1) by simp
      thus False using card_Diff_singleton[OF e] card_gt_0_iff[of P] D(1) e by auto
    qed
    thus ?thesis using q(6) y(4) by auto
  qed
  define y where "y = e ** x ** e"
  have ee: "e ** y = y" "y ** e = y" "adj e = e" "e ** adj y = adj y" "adj y ** e = adj y"
  proof -
    show 1: "e ** y = y" unfolding y_def by (simp only: matrix_mul_assoc D(5)[OF e])
    show 2: "y ** e = y" unfolding y_def by (simp only: matrix_mul_assoc[symmetric] D(5)[OF e])
    show 3: "adj e = e" by (rule D(4)[OF e])
    show "e ** adj y = adj y" "adj y ** e = adj y" using arg_cong[OF 1, of adj] arg_cong[OF 2, of adj] by (simp_all add: adj_mult 3)
  qed
  have yB: "y \<in> \<B>" "adj y \<in> \<B>" unfolding y_def using B'(2,3) eB x by simp_all
  have "\<exists>a. y + adj y = mscale a e" using yB by (intro herm) (simp_all add: add adj_add mult_add ee add.commute)
  moreover have "\<exists>a. mscale \<i> y + mscale (- \<i>) (adj y) = mscale a e"
    using yB by (intro herm) (simp_all only: add sc adj_add mult_add mult_mscale ee adj_adj complex_cnj_i complex_cnj_minus minus_minus add.commute)
  ultimately obtain a b where ab: "y + adj y = mscale a e" "mscale \<i> y + mscale (- \<i>) (adj y) = mscale b e" by blast
  have "y = mscale (1 / 2) (y + adj y) + mscale (- \<i> / 2) (mscale \<i> y + mscale (- \<i>) (adj y))" by (simp add: vec_eq_iff algebra_simps)
  also have "\<dots> = mscale (a / 2 - \<i> * b / 2) e" unfolding ab by (simp add: vec_eq_iff algebra_simps)
  finally show ?thesis unfolding y_def by blast
qed

subsection \<open>The centre\<close>

definition centre :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "centre \<B> = \<B> \<inter> commutant \<B>"

lemma subspace_centre: "corner_algebra p \<B> \<Longrightarrow> mspace.subspace (centre \<B>)"
  unfolding centre_def using corner_algebraD(1) commutant_algebra[of \<B>] by (intro mspace.subspace_inter) (auto simp: matrix_algebra_def)

lemma centre_star: "corner_algebra p \<B> \<Longrightarrow> X \<in> centre \<B> \<Longrightarrow> adj X \<in> centre \<B>"
  using commutant_star[of \<B>] by (auto simp: centre_def corner_algebra_def star_closed_def)

lemma centre_in_span:
  assumes B: "corner_algebra p \<B>" and P: "projection_family \<B> P" and c: "card P = projection_number \<B>"
  shows "centre \<B> \<subseteq> mspace.span P"
proof
  fix z assume z: "z \<in> centre \<B>"
  note D = projection_familyD[OF P]
  have "z ** e \<in> mspace.span P" if e: "e \<in> P" for e
  proof -
    obtain a where a: "e ** z ** e = mscale a e" using largest_family_minimal[OF B P c e] z by (auto simp: centre_def)
    have "e ** z = z ** e" using z D(2) e by (auto simp: centre_def commutant_def)
    hence "e ** z ** e = z ** (e ** e)" by (simp only: matrix_mul_assoc)
    hence "z ** e = mscale a e" unfolding D(5)[OF e] a ..
    thus ?thesis using e by (simp add: mspace.span_scale mspace.span_base)
  qed
  hence "(\<Sum>e\<in>P. z ** e) \<in> mspace.span P" by (rule mspace.span_sum)
  moreover have "(\<Sum>e\<in>P. z ** e) = z" unfolding matrix_sum_mult(2)[symmetric] largest_family_sum[OF B P c]
    using z corner_algebraD(6)[OF B] by (simp add: centre_def)
  ultimately show "z \<in> mspace.span P" by simp
qed

lemma independent_projection_family:
  assumes P: "projection_family \<B> P"
  shows "mspace.independent P"
proof (rule ccontr)
  note D = projection_familyD[OF P]
  assume "\<not> ?thesis"
  then obtain e where e: "e \<in> P" "e \<in> mspace.span (P - {e})" unfolding mspace.dependent_def by blast
  have "mspace.span (P - {e}) \<subseteq> {X. e ** X = 0}"
  proof (rule mspace.span_minimal)
    show "P - {e} \<subseteq> {X. e ** X = 0}" using D(6) e(1) by auto
    show "mspace.subspace {X :: complex ^ 'a ^ 'a. e ** X = 0}" by (rule mspace.subspaceI) (simp_all add: mult_add mult_mscale)
  qed
  hence "e ** e = 0" using e(2) by blast
  thus False using D(3,5)[OF e(1)] by simp
qed

lemma commuting_space_dim:
  assumes B: "corner_algebra p \<B>" and V: "mspace.subspace V" "V \<subseteq> \<B>" "star_closed V" "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> x ** y = y ** x"
  shows "mspace.dim V \<le> projection_number \<B>"
proof -
  note B' = corner_algebraD[OF B]
  let ?C = "\<B> \<inter> commutant V"
  have K: "matrix_algebra (commutant V)" "star_closed (commutant V)" using commutant_algebra commutant_star[OF V(3)] by auto
  have "p \<in> commutant V" using B'(5,6) V(2) by (auto simp: commutant_def)
  hence C: "corner_algebra p ?C" unfolding corner_algebra_def
    using K B' by (auto simp: matrix_algebra_def star_closed_def intro!: mspace.subspace_inter)
  obtain Q where Q: "projection_family ?C Q" "card Q = projection_number ?C" using largest_family by blast
  have "V \<subseteq> centre ?C" using V(2,4) by (auto simp: centre_def commutant_def)
  hence "V \<subseteq> mspace.span Q" using centre_in_span[OF C Q] by blast
  hence "mspace.dim V \<le> card Q" using projection_familyD(1)[OF Q(1)] by (rule mspace.dim_le_card)
  also have "\<dots> \<le> projection_number \<B>" unfolding Q(2) by (intro projection_number_mono) blast
  finally show ?thesis .
qed

subsection \<open>A number that grows along strict chains\<close>

text \<open>A largest family in $\mathcal B$ that is also largest in $\mathcal B'\supseteq\mathcal B$ determines $\mathcal B'$ if the
centre of $\mathcal B$ is contained in the centre of $\mathcal B'$.\<close>

lemma nonzero_corner_product:
  assumes B: "corner_algebra p \<B>" and P: "projection_family \<B> P" "card P = projection_number \<B>" and g: "g \<in> P" "e \<in> P" "w \<in> \<B>" "e ** w ** g \<noteq> 0"
  shows "\<exists>a. a \<noteq> 0 \<and> g ** adj w ** e ** w ** g = mscale a g"
proof -
  note B' = corner_algebraD[OF B] and D = projection_familyD[OF P(1)]
  have "adj w ** e ** w \<in> \<B>" using D(2) g(2) by (intro B'(3) B'(2) g(3)) auto
  from largest_family_minimal[OF B P g(1) this] obtain a where a: "g ** (adj w ** e ** w) ** g = mscale a g" by blast
  have "a \<noteq> 0"
  proof
    assume "a = 0"
    have "adj (e ** w ** g) ** (e ** w ** g) = g ** (adj w ** (e ** e) ** w) ** g"
      unfolding adj_mult D(4)[OF g(1)] D(4)[OF g(2)] by (simp only: matrix_mul_assoc)
    also have "\<dots> = 0" unfolding D(5)[OF g(2)] a \<open>a = 0\<close> by (simp add: vec_eq_iff)
    finally show False using g(4) adj_mult_self_zero by blast
  qed
  moreover have "g ** adj w ** e ** w ** g = mscale a g" using a by (simp only: matrix_mul_assoc)
  ultimately show ?thesis by blast
qed

lemma equal_algebras:
  assumes B: "corner_algebra p \<B>" and C: "corner_algebra p \<C>" and BC: "\<B> \<subseteq> \<C>"
    and n: "projection_number \<B> = projection_number \<C>" and Z: "centre \<B> \<subseteq> centre \<C>"
  shows "\<C> \<subseteq> \<B>"
proof
  note B' = corner_algebraD[OF B] and C' = corner_algebraD[OF C]
  obtain P where P: "projection_family \<B> P" "card P = projection_number \<B>" using largest_family by blast
  note D = projection_familyD[OF P(1)]
  have PC: "projection_family \<C> P" "card P = projection_number \<C>" using P BC n by (auto simp: projection_family_def)
  fix y assume y: "y \<in> \<C>"
  have "e ** y ** f \<in> \<B>" if ef: "e \<in> P" "f \<in> P" for e f
  proof (cases "e ** y ** f = 0")
    case True thus ?thesis using mspace.subspace_0[OF B'(1)] by simp
  next
    case nz: False
    have "\<exists>x\<in>\<B>. e ** x ** f \<noteq> 0"
    proof (rule ccontr)
      assume none: "\<not> ?thesis"
      define G where "G = {g \<in> P. \<exists>x\<in>\<B>. e ** x ** g \<noteq> 0}"
      define z where "z = (\<Sum>g\<in>G. g)"
      have G: "G \<subseteq> P" "finite G" using D(1) by (auto simp: G_def)
      have zB: "z \<in> \<B>" unfolding z_def using G D(2) by (intro mspace.subspace_sum[OF B'(1)]) auto
      have az: "adj z = z"
      proof -
        have "adj (\<Sum>e\<in>Q. e) = (\<Sum>e\<in>Q. e)" if "finite Q" "Q \<subseteq> P" for Q using that
          by (induction Q rule: finite_induct) (simp_all add: adj_add D(4), simp add: adj_def vec_eq_iff)
        thus ?thesis using G by (simp add: z_def)
      qed
      have zk: "z ** k = (if k \<in> G then k else 0)" if k: "k \<in> P" for k
      proof -
        have "z ** k = (\<Sum>g\<in>G. if g = k then k else 0)" unfolding z_def matrix_sum_mult using D(5,6) k G(1) by (intro sum.cong) auto
        thus ?thesis using G(2) by simp
      qed
      have gxk: "g ** x ** k = 0" if g: "g \<in> G" "k \<in> P" "k \<notin> G" "x \<in> \<B>" for g k x
      proof (rule ccontr)
        assume gz: "g ** x ** k \<noteq> 0"
        have gP: "g \<in> P" using g(1) G by blast
        obtain w where w: "w \<in> \<B>" "e ** w ** g \<noteq> 0" using g(1) by (auto simp: G_def)
        obtain a where a: "a \<noteq> 0" "g ** adj w ** e ** w ** g = mscale a g" using nonzero_corner_product[OF B P gP ef(1) w] by blast
        have "w ** g ** x \<in> \<B>" using B'(3) w(1) gP D(2) g(4) by blast
        hence "e ** (w ** g ** x) ** k = 0" using g(2,3) by (auto simp: G_def)
        hence "(g ** adj w) ** (e ** (w ** g ** x) ** k) = 0" by simp
        hence "(g ** adj w ** e ** w ** g) ** x ** k = 0" by (simp only: matrix_mul_assoc)
        hence "mscale a (g ** x ** k) = 0" unfolding a(2) mult_mscale .
        thus False using a(1) gz by (simp add: vec_eq_iff)
      qed
      have zx: "z ** x = z ** x ** z" if x: "x \<in> \<B>" for x
      proof -
        have "z ** x ** k = z ** x ** (if k \<in> G then k else 0)" if k: "k \<in> P" for k
        proof (cases "k \<in> G")
          case False
          have "z ** x ** k = (\<Sum>g\<in>G. g ** x ** k)" unfolding z_def matrix_sum_mult ..
          also have "\<dots> = 0" using gxk[OF _ k False x] by simp
          finally show ?thesis using False by simp
        qed simp
        hence "(\<Sum>k\<in>P. z ** x ** k) = (\<Sum>k\<in>P. z ** x ** (if k \<in> G then k else 0))" by (intro sum.cong) auto
        hence "z ** x ** (\<Sum>k\<in>P. k) = z ** x ** (\<Sum>k\<in>P. if k \<in> G then k else 0)" by (simp only: matrix_sum_mult)
        moreover have "(\<Sum>k\<in>P. if k \<in> G then k else 0) = z" unfolding z_def using G D(1) by (simp add: sum.If_cases Int_absorb1)
        ultimately show ?thesis unfolding largest_family_sum[OF B P] using B'(6)[OF B'(3)[OF zB x]] by simp
      qed
      have "x ** z = z ** x" if x: "x \<in> \<B>" for x
      proof -
        have "x ** z = z ** x ** z" using arg_cong[OF zx[OF B'(2)[OF x]], of adj] by (simp add: adj_mult az matrix_mul_assoc)
        thus ?thesis using zx[OF x] by simp
      qed
      hence "z \<in> centre \<B>" using zB by (simp add: centre_def commutant_def)
      hence "z ** y = y ** z" using Z y by (auto simp: centre_def commutant_def)
      moreover have "e \<in> G" using ef(1) D(2,3,5) by (auto simp: G_def intro!: bexI[of _ e])
      hence "e ** z = e" using arg_cong[OF zk[OF ef(1)], of adj] by (simp add: adj_mult az D(4)[OF ef(1)])
      moreover have "z ** f = 0" using zk[OF ef(2)] none ef(2) by (auto simp: G_def)
      moreover have "e ** y ** f = e ** z ** y ** f" using \<open>e ** z = e\<close> by simp
      hence "e ** y ** f = e ** (z ** y) ** f" by (simp only: matrix_mul_assoc)
      ultimately have "e ** y ** f = e ** (y ** z) ** f" by simp
      hence "e ** y ** f = (e ** y) ** (z ** f)" by (simp only: matrix_mul_assoc)
      thus False using nz \<open>z ** f = 0\<close> by simp
    qed
    then obtain x where x: "x \<in> \<B>" "e ** x ** f \<noteq> 0" by blast
    obtain a where a: "a \<noteq> 0" "f ** adj x ** e ** x ** f = mscale a f" using nonzero_corner_product[OF B P ef(2,1) x] by blast
    have "y ** f ** adj x \<in> \<C>" using C'(3) y x(1) BC D(2) ef(2) B'(2) by blast
    from largest_family_minimal[OF C PC ef(1) this] obtain c where c: "e ** (y ** f ** adj x) ** e = mscale c e" by blast
    have "mscale a (e ** y ** f) = (e ** y) ** (f ** adj x ** e ** x ** f)" unfolding a(2) mult_mscale ..
    also have "\<dots> = (e ** (y ** f ** adj x) ** e) ** x ** f" by (simp only: matrix_mul_assoc)
    also have "\<dots> = mscale c (e ** x ** f)" unfolding c mult_mscale ..
    finally have "mscale (1 / a) (mscale a (e ** y ** f)) = mscale (1 / a) (mscale c (e ** x ** f))" by simp
    hence "e ** y ** f = mscale (c / a) (e ** x ** f)" using a(1) by (simp add: vec_eq_iff)
    moreover have "e ** x ** f \<in> \<B>" using B'(3) x(1) ef D(2) by blast
    ultimately show ?thesis using mspace.subspace_scale[OF B'(1)] by simp
  qed
  hence "(\<Sum>e\<in>P. \<Sum>f\<in>P. e ** y ** f) \<in> \<B>" by (intro mspace.subspace_sum[OF B'(1)])
  moreover have "(\<Sum>e\<in>P. \<Sum>f\<in>P. e ** y ** f) = (\<Sum>e\<in>P. e) ** y ** (\<Sum>f\<in>P. f)" by (simp only: matrix_sum_mult) (rule sum.swap)
  ultimately show "y \<in> \<B>" unfolding largest_family_sum[OF B P] using C'(5,6) y by simp
qed

lemma centre_growth:
  assumes B: "corner_algebra p \<B>" and C: "corner_algebra p \<C>" and BC: "\<B> \<subseteq> \<C>"
  shows "projection_number \<B> + mspace.dim (centre \<C>) \<le> projection_number \<C> + mspace.dim (centre \<C> \<inter> \<B>)"
proof -
  note B' = corner_algebraD[OF B] and C' = corner_algebraD[OF C]
  obtain P where P: "projection_family \<B> P" "card P = projection_number \<B>" using largest_family by blast
  note D = projection_familyD[OF P(1)]
  let ?D = "mspace.span P" and ?Z = "centre \<C>"
  have sD: "mspace.subspace ?D" and sZ: "mspace.subspace ?Z" using subspace_centre[OF C] by simp_all
  have DB: "?D \<subseteq> \<B>" by (rule mspace.span_minimal[OF D(2) B'(1)])
  have dD: "mspace.dim ?D = projection_number \<B>" using mspace.dim_eq_card_independent[OF independent_projection_family[OF P(1)]] P(2) by simp
  have comm: "x ** y = y ** x" if "x \<in> ?D" "y \<in> ?D" for x y
  proof -
    have "P \<subseteq> commutant P" using D(6) by (auto simp: commutant_def) (metis)
    hence "?D \<subseteq> commutant P" using commutant_algebra[of P] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
    hence "P \<subseteq> commutant ?D" by (auto simp: commutant_def)
    hence "?D \<subseteq> commutant ?D" using commutant_algebra[of ?D] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
    thus ?thesis using that by (auto simp: commutant_def)
  qed
  have starD: "adj x \<in> ?D" if "x \<in> ?D" for x
    by (rule map_into_span[where f = adj and g = cnj, OF _ _ that]) (simp_all add: adj_add mult_mscale D(4) mspace.span_base)
  let ?V = "{x + y |x y. x \<in> ?D \<and> y \<in> ?Z}"
  have "mspace.dim ?V \<le> projection_number \<C>"
  proof (rule commuting_space_dim[OF C])
    show "mspace.subspace ?V" by (rule mspace.subspace_sums[OF sD sZ])
    show "?V \<subseteq> \<C>" using DB BC mspace.subspace_add[OF C'(1)] by (auto simp: centre_def)
    show "star_closed ?V" unfolding star_closed_def using starD centre_star[OF C] by (auto simp: adj_add) blast
    fix u v assume "u \<in> ?V" "v \<in> ?V"
    then obtain x y x' y' where h: "u = x + y" "v = x' + y'" "x \<in> ?D" "x' \<in> ?D" "y \<in> ?Z" "y' \<in> ?Z" by blast
    have "x \<in> \<C>" "x' \<in> \<C>" using h DB BC by auto
    moreover have "y \<in> \<C>" using h(5) by (simp add: centre_def)
    moreover have c: "u ** v = v ** u" if "u \<in> ?Z" "v \<in> \<C>" for u v using that by (simp add: centre_def commutant_def)
    ultimately have "x ** y' = y' ** x" "y ** x' = x' ** y" "y ** y' = y' ** y" using c[OF h(6)] c[OF h(5)] by metis+
    thus "u ** v = v ** u" unfolding h(1,2) mult_add using comm[OF h(3,4)] by (simp add: add_ac)
  qed
  hence "projection_number \<B> + mspace.dim ?Z \<le> projection_number \<C> + mspace.dim (?D \<inter> ?Z)"
    using mspace.dim_sums_Int[OF sD sZ] dD by simp
  moreover have "mspace.dim (?D \<inter> ?Z) \<le> mspace.dim (?Z \<inter> \<B>)" using DB by (intro mspace.dim_subset) blast
  ultimately show ?thesis by linarith
qed

theorem projection_number_strict:
  assumes B: "corner_algebra p \<B>" and C: "corner_algebra p \<C>" and BC: "\<B> \<subset> \<C>"
  shows "2 * projection_number \<B> + mspace.dim (centre \<C>) < 2 * projection_number \<C> + mspace.dim (centre \<B>)"
proof -
  note B' = corner_algebraD[OF B] and C' = corner_algebraD[OF C]
  let ?I = "centre \<C> \<inter> \<B>"
  have 1: "projection_number \<B> + mspace.dim (centre \<C>) \<le> projection_number \<C> + mspace.dim ?I" using BC by (intro centre_growth[OF B C]) auto
  have sub: "?I \<subseteq> centre \<B>" using BC by (auto simp: centre_def commutant_def)
  hence 2: "mspace.dim ?I \<le> mspace.dim (centre \<B>)" by (rule mspace.dim_subset)
  have 3: "projection_number \<B> \<le> projection_number \<C>" using BC by (intro projection_number_mono) auto
  have "\<not> (projection_number \<B> = projection_number \<C> \<and> mspace.dim ?I = mspace.dim (centre \<B>))"
  proof
    assume h: "projection_number \<B> = projection_number \<C> \<and> mspace.dim ?I = mspace.dim (centre \<B>)"
    have "?I = centre \<B>"
      using h by (intro mspace.subspace_dim_equal[OF mspace.subspace_inter[OF subspace_centre[OF C] B'(1)] subspace_centre[OF B] sub]) simp
    hence "centre \<B> \<subseteq> centre \<C>" by blast
    thus False using equal_algebras[OF B C _ _] h BC by blast
  qed
  thus ?thesis using 1 2 3 by linarith
qed

text \<open>A strict chain of such algebras has at most $2h-1$ members, where $h$ is the rank of $p$.\<close>

theorem strict_chain_bound:
  assumes B: "\<And>i. i \<le> n \<Longrightarrow> corner_algebra p (\<B> i)" and s: "\<And>i. i < n \<Longrightarrow> \<B> i \<subset> \<B> (Suc i)" and p: "p \<noteq> 0"
  shows "n + 1 \<le> 2 * range_dim p - 1"
proof -
  define f where "f i = 2 * int (projection_number (\<B> i)) - int (mspace.dim (centre (\<B> i)))" for i
  have "f i \<ge> f 0 + int i" if "i \<le> n" for i
    using that
  proof (induction i)
    case (Suc i)
    have "f i < f (Suc i)" using projection_number_strict[OF B[of i] B[of "Suc i"] s[of i]] Suc(2) by (simp add: f_def)
    thus ?case using Suc by simp
  qed simp
  hence fn: "f n \<ge> f 0 + int n" by simp
  have pc: "p \<in> centre (\<B> i)" if "i \<le> n" for i using corner_algebraD(4,5,6)[OF B[OF that]] by (simp add: centre_def commutant_def)
  have "1 \<le> mspace.dim (centre (\<B> n))"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "mspace.dim (centre (\<B> n)) = 0" by linarith
    hence "centre (\<B> n) \<subseteq> {0}" by (simp only: mspace.dim_eq_0)
    thus False using pc[of n] p by blast
  qed
  moreover have "projection_number (\<B> n) \<le> range_dim p"
  proof -
    obtain P where "projection_family (\<B> n) P" "card P = projection_number (\<B> n)" using largest_family by blast
    thus ?thesis using card_projection_family corner_algebraD(5)[OF B[of n]] by fastforce
  qed
  ultimately have u: "f n \<le> 2 * int (range_dim p) - 1" unfolding f_def by linarith
  have "f 0 \<ge> 1"
  proof -
    obtain P where P: "projection_family (\<B> 0) P" "card P = projection_number (\<B> 0)" using largest_family by blast
    have "mspace.dim (centre (\<B> 0)) \<le> card P" using centre_in_span[OF B P] projection_familyD(1)[OF P(1)] by (intro mspace.dim_le_card) auto
    moreover have "card P \<noteq> 0"
    proof
      assume "card P = 0"
      hence "P = {}" using projection_familyD(1)[OF P(1)] by simp
      thus False using largest_family_sum[OF B P] p by simp
    qed
    ultimately show ?thesis using P(2) unfolding f_def by linarith
  qed
  thus ?thesis using fn u by linarith
qed

end

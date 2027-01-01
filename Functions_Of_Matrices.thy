theory Functions_Of_Matrices
  imports Second_System
begin

section \<open>Functions of Hermitian matrices\<close>

subsection \<open>Eigenbases\<close>

lemma vec_scaleR: "r *\<^sub>R v = of_real r *s v" for v :: "complex ^ 'd::finite"
  by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])

theorem hermitian_eigenbasis:
  fixes H :: "complex ^ 'd::finite ^ 'd"
  assumes H: "adj H = H"
  shows "\<exists>(U :: complex ^ 'd ^ 'd) (l :: 'd \<Rightarrow> real). adj U ** U = mat 1 \<and> (\<forall>i. H *v (U *v axis i 1) = l i *\<^sub>R (U *v axis i 1))"
proof -
  have "finite F \<Longrightarrow> \<exists>w l. (\<forall>i\<in>F. \<forall>j\<in>F. cinner (w i) (w j) = (if i = j then 1 else 0)) \<and> (\<forall>i\<in>F. H *v w i = (l i :: real) *\<^sub>R w i)" for F :: "'d set"
  proof (induction F rule: finite_induct)
    case empty thus ?case by simp
  next
    case (insert k F)
    then obtain w l where o: "\<forall>i\<in>F. \<forall>j\<in>F. cinner (w i) (w j) = (if i = j then 1 else 0)" and e: "\<forall>i\<in>F. H *v w i = (l i :: real) *\<^sub>R w i" by blast
    define S where "S = {v. \<forall>i\<in>F. cinner (w i) v = 0}"
    have S: "subspace S" unfolding subspace_def S_def by (simp add: cinner_plus cinner_scaled)
    have inv: "H *v v \<in> S" if "v \<in> S" for v
      using that e unfolding S_def by (simp add: cinner_hermitian[OF H] cinner_scaled)
    have "vec.span (w ` F) \<noteq> UNIV"
    proof
      assume u: "vec.span (w ` F) = UNIV"
      have "CARD('d) = vec.dim (w ` F)" using vec.dim_span[of "w ` F"] unfolding u vec_dim_card .
      also have "\<dots> \<le> card (w ` F)" by (rule vec.dim_le_card') simp
      also have "\<dots> \<le> card F" by (rule card_image_le) simp
      also have "\<dots> < CARD('d)" using insert(2) by (intro psubset_card_mono) auto
      finally show False by simp
    qed
    then obtain a where "a \<notin> vec.span (w ` F)" by blast
    from orthogonal_component[OF this] obtain q where q: "\<And>i. i \<in> F \<Longrightarrow> cinner q (w i) = 0" "cinner q a = 1" by blast
    have "q \<in> S" unfolding S_def using q(1) cinner_zero_flip by blast
    moreover have "q \<noteq> 0" using q(2) by auto
    ultimately have "\<exists>v\<in>S. \<exists>c. v \<noteq> 0 \<and> H *v v = c *\<^sub>R v"
      using S inv by (intro symmetric_eigenvector) (auto simp: inner_Re_cinner cinner_hermitian[OF H])
    then obtain v c where v: "v \<in> S" "v \<noteq> 0" "H *v v = c *\<^sub>R v" by blast
    obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R v) (r *\<^sub>R v) = 1" using unit_multiple[OF v(2)] by blast
    have z: "cinner (w i) (r *\<^sub>R v) = 0" "cinner (r *\<^sub>R v) (w i) = 0" if "i \<in> F" for i
    proof -
      show "cinner (w i) (r *\<^sub>R v) = 0" using v(1) that by (simp add: S_def cinner_scaled)
      thus "cinner (r *\<^sub>R v) (w i) = 0" by (rule cinner_zero_flip)
    qed
    have er: "H *v (r *\<^sub>R v) = c *\<^sub>R (r *\<^sub>R v)" unfolding vec_scaleR matrix_vector_scale v(3) by (simp add: vec_eq_iff mult_ac)
    have n: "i \<noteq> k" if "i \<in> F" for i using that insert(2) by blast
    have "\<forall>i\<in>insert k F. \<forall>j\<in>insert k F. cinner ((w(k := r *\<^sub>R v)) i) ((w(k := r *\<^sub>R v)) j) = (if i = j then 1 else 0)"
      using o r(2) z insert(2) by (auto simp: n)
    moreover have "\<forall>i\<in>insert k F. H *v (w(k := r *\<^sub>R v)) i = (l(k := c)) i *\<^sub>R (w(k := r *\<^sub>R v)) i" using e er insert(2) by auto
    ultimately show ?case by blast
  qed
  from this[OF finite_class.finite_UNIV] obtain w :: "'d \<Rightarrow> complex ^ 'd" and l :: "'d \<Rightarrow> real"
    where w: "\<And>i j. cinner (w i) (w j) = (if i = j then 1 else 0)" "\<And>i. H *v w i = l i *\<^sub>R w i" by auto
  define U :: "complex ^ 'd ^ 'd" where "U = (\<chi> r i. w i $ r)"
  have "(adj U ** U) $ i $ j = cinner (w i) (w j)" for i j by (simp add: U_def adj_def matrix_matrix_mult_def cinner_def)
  hence "adj U ** U = mat 1" by (simp add: w(1) vec_eq_iff mat_def)
  moreover have "U *v axis i 1 = w i" for i unfolding axis_entry(2) by (simp add: U_def vec_eq_iff)
  ultimately show ?thesis using w(2) by (intro exI[of _ U] exI[of _ l]) simp
qed

subsection \<open>Diagonal matrices in an eigenbasis\<close>

definition diagonal_in :: "complex ^ 'd::finite ^ 'd \<Rightarrow> ('d \<Rightarrow> complex) \<Rightarrow> complex ^ 'd ^ 'd" where
  "diagonal_in U f = (\<Sum>i\<in>UNIV. mscale (f i) (outer (U *v axis i 1) (U *v axis i 1)))"

lemma unitary_columns: "adj U ** U = mat 1 \<Longrightarrow> cinner (U *v axis i 1) (U *v axis j 1) = (if i = j then 1 else 0)" for U :: "complex ^ 'd::finite ^ 'd"
proof -
  assume U: "adj U ** U = mat 1"
  have "cinner (U *v axis i 1) (U *v axis j 1) = (adj U ** U) $ i $ j" unfolding axis_entry(2) by (simp add: cinner_def matrix_matrix_mult_def adj_def)
  thus ?thesis unfolding U by (simp add: mat_def)
qed

lemma equal_on_columns:
  fixes U M N :: "complex ^ 'd::finite ^ 'd"
  assumes U: "adj U ** U = mat 1" and e: "\<And>i. M *v (U *v axis i 1) = N *v (U *v axis i 1)"
  shows "M = N"
proof -
  have "(M ** U) *v axis i 1 = (N ** U) *v axis i 1" for i using e[of i] by (simp only: matrix_vector_mul_assoc)
  hence "(\<chi> r. (M ** U) $ r $ i) $ j = (\<chi> r. (N ** U) $ r $ i) $ j" for i j unfolding axis_entry(2) by simp
  hence "M ** U = N ** U" by (simp add: vec_eq_iff)
  hence "M ** (U ** adj U) = N ** (U ** adj U)" by (simp only: matrix_mul_assoc)
  moreover have "U ** adj U = mat 1" using U by (simp only: matrix_left_right_inverse)
  ultimately show ?thesis by simp
qed

lemma diagonal_in_column:
  assumes U: "adj U ** U = mat 1"
  shows "diagonal_in U f *v (U *v axis j 1) = f j *s (U *v axis j 1)"
proof -
  have s: "(\<Sum>i\<in>I. F i) *v x = (\<Sum>i\<in>I. F i *v x)" for I :: "'a set" and F :: "'a \<Rightarrow> complex ^ 'a ^ 'a" and x
    by (induction I rule: infinite_finite_induct) (simp_all add: matrix_vector_mult_add_rdistrib)
  have "diagonal_in U f *v (U *v axis j 1) = (\<Sum>i\<in>UNIV. if i = j then f j *s (U *v axis j 1) else 0)"
    unfolding diagonal_in_def s mscale_vector cinner_outer unitary_columns[OF U] by (rule sum.cong) auto
  thus ?thesis by simp
qed

lemma diagonal_in_algebra:
  assumes U: "adj U ** U = mat 1"
  shows "diagonal_in U f ** diagonal_in U g = diagonal_in U (\<lambda>i. f i * g i)" "diagonal_in U (\<lambda>_. 1) = mat 1"
    "diagonal_in U f + diagonal_in U g = diagonal_in U (\<lambda>i. f i + g i)" "mscale c (diagonal_in U f) = diagonal_in U (\<lambda>i. c * f i)"
    "adj (diagonal_in U f) = diagonal_in U (\<lambda>i. cnj (f i))"
proof -
  note c = diagonal_in_column[OF U]
  show "diagonal_in U f ** diagonal_in U g = diagonal_in U (\<lambda>i. f i * g i)"
  proof (rule equal_on_columns[OF U])
    show "(diagonal_in U f ** diagonal_in U g) *v (U *v axis i 1) = diagonal_in U (\<lambda>i. f i * g i) *v (U *v axis i 1)" for i
      unfolding matrix_vector_mul_assoc[of "diagonal_in U f", symmetric] c matrix_vector_scale by (simp add: vec_eq_iff mult_ac)
  qed
  show "diagonal_in U (\<lambda>_. 1) = mat 1" by (rule equal_on_columns[OF U]) (simp add: c)
  show "diagonal_in U f + diagonal_in U g = diagonal_in U (\<lambda>i. f i + g i)"
    by (rule equal_on_columns[OF U]) (simp add: matrix_vector_mult_add_rdistrib c vec_eq_iff distrib_right)
  show "mscale c (diagonal_in U f) = diagonal_in U (\<lambda>i. c * f i)"
    by (rule equal_on_columns[OF U]) (simp add: mscale_vector c vec_eq_iff mult.assoc)
  show "adj (diagonal_in U f) = diagonal_in U (\<lambda>i. cnj (f i))"
    unfolding diagonal_in_def by (simp add: vec_eq_iff adj_def outer_def mult_ac)
qed

theorem spectral_form:
  fixes H :: "complex ^ 'd::finite ^ 'd"
  assumes "adj H = H"
  shows "\<exists>(U :: complex ^ 'd ^ 'd) (l :: 'd \<Rightarrow> real). adj U ** U = mat 1 \<and> H = diagonal_in U (\<lambda>i. of_real (l i))"
proof -
  obtain U :: "complex ^ 'd ^ 'd" and l :: "'d \<Rightarrow> real" where U: "adj U ** U = mat 1" and e: "\<And>i. H *v (U *v axis i 1) = l i *\<^sub>R (U *v axis i 1)"
    using hermitian_eigenbasis[OF assms] by blast
  have "H = diagonal_in U (\<lambda>i. of_real (l i))" by (rule equal_on_columns[OF U]) (simp add: e diagonal_in_column[OF U] vec_scaleR)
  thus ?thesis using U by blast
qed

subsection \<open>Algebras of matrices\<close>

text \<open>An algebra contains every function of its Hermitian elements.\<close>

definition matrix_algebra :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> bool" where
  "matrix_algebra \<A> \<longleftrightarrow> mspace.subspace \<A> \<and> mat 1 \<in> \<A> \<and> (\<forall>X\<in>\<A>. \<forall>Y\<in>\<A>. X ** Y \<in> \<A>)"

lemma function_in_algebra:
  fixes l :: "'d::finite \<Rightarrow> complex" and h :: "complex \<Rightarrow> complex"
  assumes A: "matrix_algebra \<A>" and U: "adj U ** U = mat 1" and H: "diagonal_in U l \<in> \<A>"
  shows "diagonal_in U (\<lambda>i. h (l i)) \<in> \<A>"
proof -
  note d = diagonal_in_algebra[OF U]
  have S: "mspace.subspace \<A>" and one: "mat 1 \<in> \<A>" and m: "\<And>X Y. X \<in> \<A> \<Longrightarrow> Y \<in> \<A> \<Longrightarrow> X ** Y \<in> \<A>" using A by (auto simp: matrix_algebra_def)
  have id: "diagonal_in U (\<lambda>i. (l i - b) * c) \<in> \<A>" for b c
  proof -
    have "diagonal_in U (\<lambda>i. (l i - b) * c) = mscale c (diagonal_in U l + mscale (- b) (mat 1))"
      unfolding d(2)[symmetric] d(3,4) by (simp add: mult.commute)
    thus ?thesis by (simp only: mspace.subspace_scale[OF S] mspace.subspace_add[OF S] H one)
  qed
  have prod: "finite B \<Longrightarrow> diagonal_in U (\<lambda>i. \<Prod>b\<in>B. (l i - b) * c b) \<in> \<A>" for B c
  proof (induction B rule: finite_induct)
    case empty show ?case using one by (simp add: d(2))
  next
    case (insert b B)
    have "diagonal_in U (\<lambda>i. \<Prod>b\<in>insert b B. (l i - b) * c b) = diagonal_in U (\<lambda>i. (l i - b) * c b) ** diagonal_in U (\<lambda>i. \<Prod>b\<in>B. (l i - b) * c b)"
      unfolding d(1) using insert(1,2) by simp
    thus ?case using m[OF id insert(3)] by simp
  qed
  let ?L = "range l"
  have e: "h (l i) = (\<Sum>a\<in>?L. h a * (\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b)))" for i
  proof -
    have "(\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b)) = (if a = l i then 1 else 0)" if "a \<in> ?L" for a
    proof (cases "a = l i")
      case True
      hence "(\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b)) = (\<Prod>b\<in>?L - {a}. 1)" by (intro prod.cong) auto
      thus ?thesis using True by simp
    next
      case False
      hence "l i \<in> ?L - {a}" by simp
      thus ?thesis using False by (simp add: prod_zero_iff) blast
    qed
    hence "(\<Sum>a\<in>?L. h a * (\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b))) = (\<Sum>a\<in>?L. if a = l i then h a else 0)" by (intro sum.cong) simp_all
    thus ?thesis by simp
  qed
  have "finite J \<Longrightarrow> diagonal_in U (\<lambda>i. \<Sum>a\<in>J. h a * (\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b))) \<in> \<A>" for J
  proof (induction J rule: finite_induct)
    case empty
    have "diagonal_in U (\<lambda>i. 0) = 0" using d(4)[of 0 "\<lambda>i. 0"] by (simp add: vec_eq_iff)
    thus ?case using mspace.subspace_0[OF S] by simp
  next
    case (insert a J)
    have "diagonal_in U (\<lambda>i. \<Sum>a\<in>insert a J. h a * (\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b)))
      = mscale (h a) (diagonal_in U (\<lambda>i. \<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b))) + diagonal_in U (\<lambda>i. \<Sum>a\<in>J. h a * (\<Prod>b\<in>?L - {a}. (l i - b) * inverse (a - b)))"
      unfolding d(3,4) using insert(1,2) by simp
    thus ?case using insert(3) prod[of "?L - {a}" "\<lambda>b. inverse (a - b)"] by (simp add: mspace.subspace_scale[OF S] mspace.subspace_add[OF S])
  qed
  from this[of ?L] show ?thesis unfolding e[symmetric] by simp
qed

theorem positive_square_root:
  fixes P :: "complex ^ 'd::finite ^ 'd"
  assumes A: "matrix_algebra \<A>" and P: "P \<in> \<A>" "positive_matrix P"
  shows "\<exists>B\<in>\<A>. positive_matrix B \<and> B ** B = P"
proof -
  have H: "adj P = P" using P(2) by (simp add: positive_matrix_def)
  obtain U :: "complex ^ 'd ^ 'd" and l :: "'d \<Rightarrow> real" where U: "adj U ** U = mat 1" and p: "P = diagonal_in U (\<lambda>i. of_real (l i))"
    using spectral_form[OF H] by blast
  have l: "l i \<ge> 0" for i
  proof -
    have "cinner (U *v axis i 1) (P *v (U *v axis i 1)) = of_real (l i)" unfolding p diagonal_in_column[OF U] cinner_scale_right unitary_columns[OF U] by simp
    thus ?thesis using P(2) unfolding positive_matrix_def by (metis Re_complex_of_real)
  qed
  define B where "B = diagonal_in U (\<lambda>i. of_real (sqrt (l i)))"
  have "B \<in> \<A>" using function_in_algebra[OF A U, of "\<lambda>i. of_real (l i)" "\<lambda>z. of_real (sqrt (Re z))"] P(1) unfolding p B_def by simp
  moreover have "B ** B = P" unfolding B_def p diagonal_in_algebra(1)[OF U] using l by (simp flip: of_real_mult)
  moreover have "positive_matrix B"
  proof -
    have e: "B = (\<Sum>i\<in>UNIV. outer (of_real (sqrt (sqrt (l i))) *s (U *v axis i 1)) (of_real (sqrt (sqrt (l i))) *s (U *v axis i 1)))"
    proof -
      have "complex_of_real (sqrt (l i)) = of_real (sqrt (sqrt (l i))) * of_real (sqrt (sqrt (l i)))" for i using l[of i] by (simp flip: of_real_mult)
      thus ?thesis unfolding B_def diagonal_in_def by (simp add: vec_eq_iff outer_def mult_ac)
    qed
    show ?thesis by (subst e) (rule positive_outer_sum)
  qed
  ultimately show ?thesis by blast
qed

end

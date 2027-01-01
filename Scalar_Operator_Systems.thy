theory Scalar_Operator_Systems
  imports All_Channels
begin

section \<open>Channels whose operator system is scalar\<close>

text \<open>A density matrix is a positive matrix of trace one.  The matrix $X\otimes\rho$ acts on pairs.\<close>

definition density :: "complex ^ 'k::finite ^ 'k \<Rightarrow> bool" where
  "density \<rho> \<longleftrightarrow> positive_matrix \<rho> \<and> (\<Sum>i\<in>UNIV. \<rho> $ i $ i) = 1"

definition tensor :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'k::finite ^ 'k \<Rightarrow> complex ^ ('d \<times> 'k) ^ ('d \<times> 'k)" where
  "tensor X Y = (\<chi> p q. X $ fst p $ fst q * Y $ snd p $ snd q)"

lemma scalar_products:
  assumes "operator_system A = mspace.span {mat 1}"
  shows "\<exists>c. \<forall>i j. adj (A i) ** A j = mscale (c i j) (mat 1)"
proof -
  have "\<exists>c. adj (A i) ** A j = mscale c (mat 1)" for i j
  proof -
    have "products A (i, j) \<in> mspace.span {mat 1}" unfolding assms[symmetric] operator_system_def by (intro mspace.span_base rangeI)
    thus ?thesis unfolding mspace.span_singleton by (auto simp: products_def)
  qed
  thus ?thesis by metis
qed

lemma tensor_outer:
  fixes b :: "'i \<Rightarrow> complex ^ 'k::finite" and X :: "complex ^ 'd::finite ^ 'd"
  defines "B \<equiv> \<lambda>i. (\<chi> p y. if fst p = y then b i $ snd p else 0) :: complex ^ 'd ^ ('d \<times> 'k)"
  shows "(\<Sum>i\<in>I. B i ** X ** adj (B i)) = tensor X (\<Sum>i\<in>I. outer (b i) (b i))"
proof -
  have "(B i ** X ** adj (B i)) $ p $ q = X $ fst p $ fst q * (b i $ snd p * cnj (b i $ snd q))" for i p q
  proof -
    have 1: "(B i ** X) $ p $ y = b i $ snd p * X $ fst p $ y" for y
    proof -
      have "(B i ** X) $ p $ y = (\<Sum>z\<in>UNIV. if z = fst p then b i $ snd p * X $ z $ y else 0)"
        unfolding matrix_matrix_mult_def B_def vec_lambda_beta by (rule sum.cong) auto
      thus ?thesis by simp
    qed
    have "(B i ** X ** adj (B i)) $ p $ q = (\<Sum>y\<in>UNIV. (B i ** X) $ p $ y * cnj (B i $ q $ y))" by (simp add: matrix_matrix_mult_def adj_def)
    also have "\<dots> = (\<Sum>y\<in>UNIV. if y = fst q then b i $ snd p * X $ fst p $ y * cnj (b i $ snd q) else 0)"
      unfolding 1 by (rule sum.cong) (auto simp: B_def)
    finally show ?thesis by (simp add: mult_ac)
  qed
  thus ?thesis by (simp add: vec_eq_iff tensor_def outer_def sum_distrib_left)
qed

lemma outer_sum_form: "cinner v ((\<Sum>i\<in>I. outer (b i) (b i)) *v v) = of_real (\<Sum>i\<in>I. (cmod (cinner v (b i)))\<^sup>2)" for b :: "'i \<Rightarrow> complex ^ 'k::finite"
proof (induction I rule: infinite_finite_induct)
  case (insert i I)
  have "cinner v (outer (b i) (b i) *v v) = of_real ((cmod (cinner v (b i)))\<^sup>2)"
    unfolding cinner_outer cinner_scale_right using cinner_mult_flip[of v "b i"] by (simp add: mult.commute)
  thus ?case using insert by (simp add: matrix_vector_mult_add_rdistrib cinner_plus)
qed simp_all

lemma positive_outer_sum: "positive_matrix (\<Sum>i\<in>I. outer (b i) (b i))" for b :: "'i \<Rightarrow> complex ^ 'k::finite"
proof -
  have "adj (\<Sum>i\<in>I. outer (b i) (b i)) = (\<Sum>i\<in>I. outer (b i) (b i))" by (simp add: adj_def outer_def vec_eq_iff mult.commute)
  thus ?thesis unfolding positive_matrix_def outer_sum_form by (simp add: sum_nonneg)
qed

theorem scalar_system_tensor:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  assumes ch: "channel A" and S: "operator_system A = mspace.span {mat 1}"
  shows "\<exists>(\<rho> :: complex ^ 'k ^ 'k) (V :: complex ^ ('d \<times> 'k) ^ 'r). density \<rho> \<and> (\<forall>X. kraus_map A X = V ** tensor X \<rho> ** adj V) \<and>
    (\<forall>X Y u v. cinner (V *v (tensor X \<rho> *v u)) (V *v (tensor Y \<rho> *v v)) = cinner (tensor X \<rho> *v u) (tensor Y \<rho> *v v))"
proof -
  obtain c where c: "\<And>i j. adj (A i) ** A j = mscale (c i j) (mat 1)" using scalar_products[OF S] by blast
  obtain z :: 'd where True by blast
  define C :: "complex ^ 'k ^ 'k" where "C = (\<chi> i j. c i j)"
  have "C = (\<Sum>r\<in>UNIV. outer (\<chi> i. cnj (A i $ r $ z)) (\<chi> i. cnj (A i $ r $ z)))"
  proof -
    have "c i j = (\<Sum>r\<in>UNIV. cnj (A i $ r $ z) * A j $ r $ z)" for i j
      using arg_cong[OF c[of i j], of "\<lambda>M. M $ z $ z"] by (simp add: matrix_matrix_mult_def adj_def mat_def)
    thus ?thesis by (simp add: C_def vec_eq_iff outer_def)
  qed
  hence "positive_matrix C" using positive_outer_sum[of "\<lambda>r. \<chi> i. cnj (A i $ r $ z)" UNIV] by simp
  then obtain D :: "complex ^ 'k ^ 'k" where D: "C = adj D ** D" using positive_factorization by blast
  define b where "b i = (\<chi> k. D $ k $ i)" for i
  have bb: "cinner (b i) (b j) = c i j" for i j
    using arg_cong[OF D, of "\<lambda>M. M $ i $ j"] by (simp add: C_def b_def cinner_def matrix_matrix_mult_def adj_def)
  define B where "B i = ((\<chi> p y. if fst p = y then b i $ snd p else 0) :: complex ^ 'd ^ ('d \<times> 'k))" for i
  have BB: "adj (B i) ** B j = mscale (c i j) (mat 1)" for i j
  proof -
    have "(adj (B i) ** B j) $ x $ y = mscale (c i j) (mat 1) $ x $ y" for x y
    proof -
      have "(adj (B i) ** B j) $ x $ y = (\<Sum>a\<in>UNIV. \<Sum>k\<in>UNIV. cnj (B i $ (a, k) $ x) * B j $ (a, k) $ y)"
        by (simp add: matrix_matrix_mult_def adj_def sum_over_pairs)
      also have "\<dots> = (\<Sum>a\<in>UNIV. if a = x then (if x = y then cinner (b i) (b j) else 0) else 0)"
        by (rule sum.cong) (auto simp: B_def cinner_def)
      finally show ?thesis by (simp add: bb mat_def)
    qed
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  define \<rho> where "\<rho> = (\<Sum>i\<in>UNIV. outer (b i) (b i))"
  have t: "tensor X \<rho> = (\<Sum>i\<in>UNIV. B i ** X ** adj (B i))" for X unfolding \<rho>_def B_def tensor_outer ..
  have "adj (B i) ** B j = adj (A i) ** A j" for i j unfolding BB c ..
  from channels_with_equal_blocks[of B A, OF this] obtain V :: "complex ^ ('d \<times> 'k) ^ 'r"
    where V: "\<And>i. V ** B i = A i" and iso: "\<And>u w. u \<in> vec.span (\<Union>i. range (\<lambda>v. B i *v v)) \<Longrightarrow> w \<in> vec.span (\<Union>i. range (\<lambda>v. B i *v v)) \<Longrightarrow> cinner (V *v u) (V *v w) = cinner u w"
    by blast
  have "density \<rho>" unfolding density_def
  proof
    show "positive_matrix \<rho>" unfolding \<rho>_def by (rule positive_outer_sum)
    have "(\<Sum>k\<in>UNIV. \<rho> $ k $ k) = (\<Sum>k\<in>UNIV. \<Sum>i\<in>UNIV. cnj (b i $ k) * b i $ k)" by (simp add: \<rho>_def outer_def mult.commute)
    also have "\<dots> = (\<Sum>i\<in>UNIV. c i i)" unfolding bb[symmetric] cinner_def by (rule sum.swap)
    also have "\<dots> = (\<Sum>i\<in>UNIV. adj (A i) ** A i) $ z $ z" by (simp add: c mat_def)
    finally show "(\<Sum>k\<in>UNIV. \<rho> $ k $ k) = 1" using ch unfolding channel_def by (simp only: mat_def vec_lambda_beta if_True simp_thms)
  qed
  moreover have "kraus_map A X = V ** tensor X \<rho> ** adj V" for X
  proof -
    have l: "V ** (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. V ** F i)" and r: "(\<Sum>i\<in>I. G i) ** adj V = (\<Sum>i\<in>I. G i ** adj V)"
      for I :: "'k set" and F :: "'k \<Rightarrow> complex ^ ('d \<times> 'k) ^ ('d \<times> 'k)" and G :: "'k \<Rightarrow> complex ^ ('d \<times> 'k) ^ 'r"
      by (induction I rule: infinite_finite_induct) (simp_all add: matrix_add_ldistrib, simp_all add: matrix_matrix_mult_def vec_eq_iff sum.distrib distrib_right)
    have "V ** (B i ** X ** adj (B i)) ** adj V = A i ** X ** adj (A i)" for i unfolding V[symmetric] adj_mult by (simp add: matrix_mul_assoc)
    thus ?thesis unfolding t l r kraus_map_def by simp
  qed
  moreover have "tensor X \<rho> *v u \<in> vec.span (\<Union>i. range (\<lambda>v. B i *v v))" for X u
  proof -
    have "(\<Sum>i\<in>I. F i) *v u = (\<Sum>i\<in>I. F i *v u)" for I :: "'k set" and F :: "'k \<Rightarrow> complex ^ ('d \<times> 'k) ^ ('d \<times> 'k)"
      by (induction I rule: infinite_finite_induct) (simp_all add: matrix_vector_mult_add_rdistrib)
    hence "tensor X \<rho> *v u = (\<Sum>i\<in>UNIV. B i *v (X *v (adj (B i) *v u)))" unfolding t by (simp only: matrix_vector_mul_assoc matrix_mul_assoc)
    moreover have "B i *v v \<in> (\<Union>i. range (\<lambda>v. B i *v v))" for i v by blast
    ultimately show ?thesis by (simp only: vec.span_sum vec.span_base)
  qed
  ultimately show ?thesis using iso by blast
qed


text \<open>Conversely, such a map has the operator system $\mathbb CI$.\<close>

lemma in_range_of_outer_sum: "\<exists>u. (\<Sum>i\<in>UNIV. outer (b i) (b i)) *v u = b k" for b :: "'i::finite \<Rightarrow> complex ^ 'k::finite"
proof (rule ccontr)
  let ?M = "\<Sum>i\<in>UNIV. outer (b i) (b i)"
  assume n: "\<not> ?thesis"
  have "vec.subspace (range (\<lambda>u. ?M *v u))"
  proof (rule vec.subspaceI)
    show "0 \<in> range (\<lambda>u. ?M *v u)" by (rule range_eqI[of _ _ 0]) simp
    show "x + y \<in> range (\<lambda>u. ?M *v u)" if h: "x \<in> range (\<lambda>u. ?M *v u)" "y \<in> range (\<lambda>u. ?M *v u)" for x y
    proof -
      obtain u v where "x = ?M *v u" "y = ?M *v v" using h by blast
      hence "x + y = ?M *v (u + v)" by (simp only: matrix_vector_right_distrib)
      thus ?thesis by (rule range_eqI)
    qed
    show "c *s x \<in> range (\<lambda>u. ?M *v u)" if h: "x \<in> range (\<lambda>u. ?M *v u)" for c x
    proof -
      obtain u where "x = ?M *v u" using h by blast
      hence "c *s x = ?M *v (c *s u)" by (simp only: matrix_vector_scale)
      thus ?thesis by (rule range_eqI)
    qed
  qed
  hence "vec.span (range (\<lambda>u. ?M *v u)) = range (\<lambda>u. ?M *v u)" by (simp only: vec.span_eq_iff)
  hence "b k \<notin> vec.span (range (\<lambda>u. ?M *v u))" using n by (metis rangeE)
  from orthogonal_component[OF this] obtain q where q: "\<And>u. cinner q (?M *v u) = 0" and k: "cinner q (b k) = 1" by blast
  have "cinner q (?M *v q) = of_real (\<Sum>i\<in>UNIV. (cmod (cinner q (b i)))\<^sup>2)" by (rule outer_sum_form)
  hence "(\<Sum>i\<in>UNIV. (cmod (cinner q (b i)))\<^sup>2) = 0" unfolding q by (metis of_real_eq_0_iff)
  hence "(cmod (cinner q (b k)))\<^sup>2 = 0" by (subst (asm) sum_nonneg_eq_0_iff) simp_all
  thus False using k by simp
qed

lemma scalar_from_orthogonal_pairs:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  assumes h: "\<And>x y. cinner x y = 0 \<Longrightarrow> cinner x (M *v y) = 0"
  shows "\<exists>c. M = mscale c (mat 1)"
proof -
  let ?e = "\<lambda>a. axis a 1 :: complex ^ 'd"
  have en: "cinner (?e a) (M *v ?e b) = M $ a $ b" for a b unfolding axis_entry by simp
  have o: "cinner (?e a) (?e b) = (if a = b then 1 else 0)" for a b unfolding axis_entry(1) by (simp add: axis_def)
  have off: "M $ a $ b = 0" if "a \<noteq> b" for a b using h[of "?e a" "?e b"] that unfolding en o by simp
  have diag: "M $ a $ a = M $ b $ b" for a b
  proof (cases "a = b")
    case False
    have "cinner (?e a + ?e b) (?e a - ?e b) = 0" using False by (simp add: cinner_plus cinner_diff o)
    hence "cinner (?e a + ?e b) (M *v (?e a - ?e b)) = 0" by (rule h)
    hence "M $ a $ a + M $ b $ a - (M $ a $ b + M $ b $ b) = 0" by (simp only: matrix_vector_mult_diff_distrib cinner_plus cinner_diff en)
    thus ?thesis using off False by simp
  qed simp
  obtain z :: 'd where True by blast
  have "M = mscale (M $ z $ z) (mat 1)" unfolding vec_eq_iff using off diag[of _ z] by (auto simp: mat_def)
  thus ?thesis by blast
qed

theorem tensor_system_scalar:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite" and \<rho> :: "complex ^ 'm::finite ^ 'm" and V :: "complex ^ ('d \<times> 'm) ^ 'r"
  assumes ch: "channel A" and A: "\<And>X. kraus_map A X = V ** tensor X \<rho> ** adj V"
    and V: "\<And>X Y u v. cinner (V *v (tensor X \<rho> *v u)) (V *v (tensor Y \<rho> *v v)) = cinner (tensor X \<rho> *v u) (tensor Y \<rho> *v v)"
  shows "operator_system A = mspace.span {mat 1}"
proof -
  have t: "cinner (tensor (outer x x) \<rho> *v u) (tensor (outer y y) \<rho> *v v) = 0" if "cinner x y = 0" for x y :: "complex ^ 'd" and u v :: "complex ^ ('d \<times> 'm)"
  proof -
    define f where "f w a = (\<Sum>q\<in>UNIV. cnj (w $ fst q) * \<rho> $ a $ snd q * u $ q)" for w :: "complex ^ 'd" and a
    define g where "g w a = (\<Sum>q\<in>UNIV. cnj (w $ fst q) * \<rho> $ a $ snd q * v $ q)" for w :: "complex ^ 'd" and a
    have 1: "(tensor (outer x x) \<rho> *v u) $ (b, a) = x $ b * f x a" for a b
      unfolding matrix_vector_mult_def tensor_def outer_def f_def vec_lambda_beta fst_conv snd_conv sum_distrib_left by (rule sum.cong) (simp_all add: mult_ac)
    have 2: "(tensor (outer y y) \<rho> *v v) $ (b, a) = y $ b * g y a" for a b
      unfolding matrix_vector_mult_def tensor_def outer_def g_def vec_lambda_beta fst_conv snd_conv sum_distrib_left by (rule sum.cong) (simp_all add: mult_ac)
    have "cinner (tensor (outer x x) \<rho> *v u) (tensor (outer y y) \<rho> *v v) = (\<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. (cnj (x $ b) * y $ b) * (cnj (f x a) * g y a))"
      unfolding cinner_def sum_over_pairs 1 2 by (simp add: mult_ac)
    also have "\<dots> = cinner x y * (\<Sum>a\<in>UNIV. cnj (f x a) * g y a)" unfolding cinner_def sum_product ..
    finally show ?thesis using that by simp
  qed
  have "\<exists>c. adj (A i) ** A j = mscale c (mat 1)" for i j
  proof (rule scalar_from_orthogonal_pairs)
    fix x y :: "complex ^ 'd" assume o: "cinner x y = 0"
    have rng: "\<exists>u. kraus_map A (outer w w) *v u = A k *v w" for w k
    proof -
      have "kraus_map A (outer w w) = (\<Sum>i\<in>UNIV. outer (A i *v w) (A i *v w))"
        unfolding kraus_map_def by (rule sum.cong[OF refl]) (simp add: matrix_matrix_mult_def outer_def adj_def matrix_vector_mult_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)
      thus ?thesis using in_range_of_outer_sum[of "\<lambda>i. A i *v w" k] by simp
    qed
    obtain u v where u: "kraus_map A (outer x x) *v u = A i *v x" and v: "kraus_map A (outer y y) *v v = A j *v y" using rng by meson
    have "cinner (A i *v x) (A j *v y) = 0" unfolding u[symmetric] v[symmetric] A matrix_vector_mul_assoc[symmetric] V by (rule t[OF o])
    thus "cinner x ((adj (A i) ** A j) *v y) = 0" unfolding cinner_through_product .
  qed
  then obtain c where c: "\<And>i j. adj (A i) ** A j = mscale (c i j) (mat 1)" by metis
  show ?thesis
  proof
    show "operator_system A \<subseteq> mspace.span {mat 1}" unfolding operator_system_def
      by (intro mspace.span_minimal) (auto simp: products_def c mspace.span_scale mspace.span_base)
    have "mat 1 = (\<Sum>i\<in>UNIV. products A (i, i))" using ch by (simp add: products_def channel_def)
    also have "\<dots> \<in> operator_system A" unfolding operator_system_def by (intro mspace.span_sum mspace.span_base rangeI)
    finally show "mspace.span {mat 1} \<subseteq> operator_system A" by (intro mspace.span_minimal) (simp_all add: operator_system_def)
  qed
qed

end

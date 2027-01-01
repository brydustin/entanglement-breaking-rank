theory Noiseless_Form
  imports Double_Commutant Channel_With_System
begin

section \<open>A channel with Kraus operators in the generated algebra\<close>

definition block :: "'k::finite \<Rightarrow> 'k \<Rightarrow> complex ^ ('k \<times> 'd::finite) ^ ('k \<times> 'd) \<Rightarrow> complex ^ 'd ^ 'd" where
  "block i j M = (\<chi> x y. M $ (i, x) $ (j, y))"

lemma block_mult: "block i j (M ** N) = (\<Sum>k\<in>UNIV. block i k M ** block k j N)" for M N :: "complex ^ ('k::finite \<times> 'd::finite) ^ ('k \<times> 'd)"
  by (simp add: block_def matrix_matrix_mult_def vec_eq_iff sum_over_pairs)

lemma blocks_algebra:
  assumes A: "matrix_algebra \<A>"
  shows "matrix_algebra {M :: complex ^ ('k::finite \<times> 'd::finite) ^ ('k \<times> 'd). \<forall>i j. block i j M \<in> \<A>}"
proof -
  have S: "mspace.subspace \<A>" and one: "mat 1 \<in> \<A>" and m: "\<And>X Y. X \<in> \<A> \<Longrightarrow> Y \<in> \<A> \<Longrightarrow> X ** Y \<in> \<A>" using A by (auto simp: matrix_algebra_def)
  have b: "block i j 0 = 0" "block i j (M + N) = block i j M + block i j N" "block i j (mscale c M) = mscale c (block i j M)"
    "block i j (mat 1) = (if i = j then mat 1 else 0)" for i j c and M N :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)"
    by (simp_all add: block_def vec_eq_iff mat_def)
  show ?thesis
    unfolding matrix_algebra_def
  proof (intro conjI ballI)
    show "mspace.subspace {M :: complex ^ ('k \<times> 'd) ^ ('k \<times> 'd). \<forall>i j. block i j M \<in> \<A>}"
      by (rule mspace.subspaceI) (simp_all add: b mspace.subspace_0[OF S] mspace.subspace_add[OF S] mspace.subspace_scale[OF S])
    show "mat 1 \<in> {M :: complex ^ ('k \<times> 'd) ^ ('k \<times> 'd). \<forall>i j. block i j M \<in> \<A>}" using one mspace.subspace_0[OF S] by (simp add: b)
    fix M N :: "complex ^ ('k \<times> 'd) ^ ('k \<times> 'd)" assume "M \<in> {M. \<forall>i j. block i j M \<in> \<A>}" "N \<in> {M. \<forall>i j. block i j M \<in> \<A>}"
    thus "M ** N \<in> {M. \<forall>i j. block i j M \<in> \<A>}" by (simp add: block_mult m mspace.subspace_sum[OF S])
  qed
qed

lemma generated_algebra_algebra: "matrix_algebra (generated_algebra S)" "star_closed (generated_algebra S)" "S \<subseteq> generated_algebra S"
proof -
  have "mspace.subspace (generated_algebra S)" unfolding generated_algebra_def by (rule mspace.subspace_Inter) (simp add: matrix_algebra_def)
  thus "matrix_algebra (generated_algebra S)" unfolding matrix_algebra_def by (simp add: generated_algebra_def) (simp add: matrix_algebra_def)
  show "star_closed (generated_algebra S)" "S \<subseteq> generated_algebra S" by (auto simp: generated_algebra_def star_closed_def)
qed

lemma kraus_map_after:
  fixes B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 's::finite" and W :: "complex ^ 's ^ 'r::finite"
  assumes "\<And>i. W ** B i = A i"
  shows "kraus_map A X = W ** kraus_map B X ** adj W"
proof -
  have "W ** (B i ** X ** adj (B i)) ** adj W = A i ** X ** adj (A i)" for i unfolding assms[symmetric] adj_mult by (simp only: matrix_mul_assoc)
  thus ?thesis unfolding kraus_map_def matrix_sum_mult by simp
qed

theorem noiseless_form:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  assumes ch: "channel A"
  shows "\<exists>(B :: 'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd)) (W :: complex ^ ('k \<times> 'd) ^ 'r). channel B \<and> operator_system B = operator_system A
    \<and> (\<forall>j i. (\<chi> x y. B j $ (i, x) $ y) \<in> generated_algebra (operator_system A)) \<and> (\<forall>X. kraus_map A X = W ** kraus_map B X ** adj W)
    \<and> (\<forall>u\<in>vec.span (\<Union>i. range (\<lambda>v. B i *v v)). \<forall>w\<in>vec.span (\<Union>i. range (\<lambda>v. B i *v v)). cinner (W *v u) (W *v w) = cinner u w)"
proof -
  let ?A = "generated_algebra (operator_system A)"
  define P where "P i j = adj (A i) ** A j" for i j
  have "products A (i, j) \<in> operator_system A" for i j unfolding operator_system_def by (intro mspace.span_base rangeI)
  hence PA: "P i j \<in> ?A" for i j using generated_algebra_algebra(3) by (auto simp: P_def products_def)
  have "positive_matrix (block_matrix P)" unfolding P_def by (intro positive_block_matrix blocks_of_channel ch)
  moreover have "block i j (block_matrix P) = P i j" for i j by (simp add: block_def block_matrix_def vec_eq_iff)
  moreover from this have "block_matrix P \<in> {M. \<forall>i j. block i j M \<in> ?A}" using PA by simp
  ultimately have "\<exists>R\<in>{M. \<forall>i j. block i j M \<in> ?A}. positive_matrix R \<and> R ** R = block_matrix P"
    by (intro positive_square_root[OF blocks_algebra[OF generated_algebra_algebra(1)]])
  then obtain R where R: "\<And>i j. block i j R \<in> ?A" "positive_matrix R" "R ** R = block_matrix P" by blast
  define B :: "'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd)" where "B j = (\<chi> p y. R $ p $ (j, y))" for j
  have BB: "adj (B i) ** B j = P i j" for i j
  proof -
    have "(adj (B i) ** B j) $ x $ y = (adj R ** R) $ (i, x) $ (j, y)" for x y by (simp add: B_def matrix_matrix_mult_def adj_def)
    moreover have "adj R = R" using R(2) by (simp add: positive_matrix_def)
    ultimately have "(adj (B i) ** B j) $ x $ y = P i j $ x $ y" for x y by (simp add: R(3) block_matrix_def)
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  have "channel B" using ch by (simp add: channel_def BB P_def)
  moreover have "products B = products A" by (simp add: fun_eq_iff products_def BB P_def)
  hence "operator_system B = operator_system A" by (simp add: operator_system_def)
  moreover have "(\<chi> x y. B j $ (i, x) $ y) \<in> ?A" for i j using R(1)[of i j] by (simp add: B_def block_def)
  moreover have "adj (B i) ** B j = adj (A i) ** A j" for i j unfolding BB P_def ..
  from channels_with_equal_blocks[of B A, OF this] obtain W :: "complex ^ ('k \<times> 'd) ^ 'r" where W: "\<And>i. W ** B i = A i"
    "\<forall>u\<in>vec.span (\<Union>i. range (\<lambda>v. B i *v v)). \<forall>w\<in>vec.span (\<Union>i. range (\<lambda>v. B i *v v)). cinner (W *v u) (W *v w) = cinner u w" by blast
  ultimately show ?thesis using kraus_map_after[of W B A, OF W(1)] by blast
qed

text \<open>If the operator system lies in $M_n\otimes I_m$, then the channel acts on the first factor only.\<close>

definition tensor_one :: "complex ^ 'n::finite ^ 'r::finite \<Rightarrow> complex ^ ('n \<times> 'm::finite) ^ ('r \<times> 'm)" where
  "tensor_one X = (\<chi> p q. if snd p = snd q then X $ fst p $ fst q else 0)"

lemma tensor_one_products:
  fixes X Y :: "complex ^ 'n::finite ^ 'r::finite"
  shows "adj (tensor_one X) ** (tensor_one Y :: complex ^ ('n \<times> 'm::finite) ^ ('r \<times> 'm)) = tensor_one (adj X ** Y)"
proof -
  have "(adj (tensor_one X) ** (tensor_one Y :: complex ^ ('n \<times> 'm) ^ ('r \<times> 'm))) $ p $ q = tensor_one (adj X ** Y) $ p $ q" for p q :: "'n \<times> 'm"
  proof -
    have "(adj (tensor_one X) ** (tensor_one Y :: complex ^ ('n \<times> 'm) ^ ('r \<times> 'm))) $ p $ q
      = (\<Sum>r\<in>UNIV. \<Sum>m\<in>(UNIV :: 'm set). if m = snd p then (if snd p = snd q then cnj (X $ r $ fst p) * Y $ r $ fst q else 0) else 0)"
      unfolding matrix_matrix_mult_def adj_def tensor_one_def vec_lambda_beta sum_over_pairs fst_conv snd_conv by (intro sum.cong refl) auto
    thus ?thesis by (simp add: tensor_one_def matrix_matrix_mult_def adj_def)
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

theorem noiseless_factor:
  fixes A :: "'k::finite \<Rightarrow> complex ^ ('n::finite \<times> 'm::finite) ^ 'r::finite"
  assumes ch: "channel A" and S: "operator_system A \<subseteq> range tensor_one"
  shows "\<exists>(b :: 'k \<Rightarrow> complex ^ 'n ^ ('k \<times> 'n)) (W :: complex ^ (('k \<times> 'n) \<times> 'm) ^ 'r). channel b \<and> operator_system A = tensor_one ` operator_system b
    \<and> (\<forall>X. kraus_map A X = W ** kraus_map (\<lambda>i. tensor_one (b i)) X ** adj W)
    \<and> (\<forall>u\<in>vec.span (\<Union>i. range (\<lambda>v. tensor_one (b i) *v v)). \<forall>w\<in>vec.span (\<Union>i. range (\<lambda>v. tensor_one (b i) *v v)). cinner (W *v u) (W *v w) = cinner u w)"
proof -
  obtain z :: 'm where True by blast
  have "products A (i, j) \<in> operator_system A" for i j unfolding operator_system_def by (intro mspace.span_base rangeI)
  hence "products A (i, j) \<in> range tensor_one" for i j using S by blast
  hence "\<exists>X. adj (A i) ** A j = tensor_one X" for i j unfolding products_def by auto
  then obtain p where p: "\<And>i j. adj (A i) ** A j = tensor_one (p i j)" by metis
  have e: "p i j $ x $ y = (adj (A i) ** A j) $ (x, z) $ (y, z)" for i j x y unfolding p by (simp add: tensor_one_def)
  have "positive_blocks p"
  proof -
    define J :: "complex ^ 'n ^ ('n \<times> 'm)" where "J = (\<chi> q y. if q = (y, z) then 1 else 0)"
    have Jr: "(M ** J) $ r $ y = M $ r $ (y, z)" for M :: "complex ^ ('n \<times> 'm) ^ 'l::finite" and r y
      unfolding matrix_matrix_mult_def J_def by (simp add: if_distrib cong: if_cong)
    have ent: "(adj M ** N) $ a $ b = (\<Sum>r\<in>UNIV. cnj (M $ r $ a) * N $ r $ b)" for M N :: "complex ^ 'l::finite ^ 'r" and a b
      by (simp add: matrix_matrix_mult_def adj_def)
    have "adj (A i ** J) ** (A j ** J) = p i j" for i j
      unfolding vec_eq_iff e ent Jr by simp
    hence pJ: "p = (\<lambda>i j. adj (A i ** J) ** (A j ** J))" by (simp add: fun_eq_iff)
    show ?thesis unfolding pJ positive_blocks_def block_form_of_products by (simp add: adj_mult cinner_self norm_sq_nonneg)
  qed
  moreover have "(\<Sum>i\<in>UNIV. p i i) = mat 1"
  proof -
    have "(\<Sum>i\<in>UNIV. p i i) $ x $ y = (\<Sum>i\<in>UNIV. adj (A i) ** A i) $ (x, z) $ (y, z)" for x y by (simp add: e)
    thus ?thesis using ch by (simp add: channel_def vec_eq_iff mat_def)
  qed
  ultimately obtain b :: "'k \<Rightarrow> complex ^ 'n ^ ('k \<times> 'n)" where b: "channel b" "\<And>i j. adj (b i) ** b j = p i j" using channel_of_blocks by blast
  have "adj (tensor_one (b i) :: complex ^ ('n \<times> 'm) ^ (('k \<times> 'n) \<times> 'm)) ** tensor_one (b j) = adj (A i) ** A j" for i j unfolding tensor_one_products b(2) p ..
  from channels_with_equal_blocks[of "\<lambda>i. tensor_one (b i)" A, OF this] obtain W :: "complex ^ (('k \<times> 'n) \<times> 'm) ^ 'r" where W: "\<And>i. W ** tensor_one (b i) = A i"
    "\<forall>u\<in>vec.span (\<Union>i. range (\<lambda>v. tensor_one (b i) *v v)). \<forall>w\<in>vec.span (\<Union>i. range (\<lambda>v. tensor_one (b i) *v v)). cinner (W *v u) (W *v w) = cinner u w" by blast
  have "operator_system A = tensor_one ` operator_system b"
  proof -
    have t: "tensor_one (X + Y) = tensor_one X + (tensor_one Y :: complex ^ ('n \<times> 'm) ^ ('n \<times> 'm))" "tensor_one (mscale c X) = mscale c (tensor_one X :: complex ^ ('n \<times> 'm) ^ ('n \<times> 'm))"
      for X Y :: "complex ^ 'n ^ 'n" and c by (simp_all add: tensor_one_def vec_eq_iff)
    interpret t: Vector_Spaces.linear mscale mscale "tensor_one :: complex ^ 'n ^ 'n \<Rightarrow> complex ^ ('n \<times> 'm) ^ ('n \<times> 'm)"
      by unfold_locales (simp_all add: t)
    have "range (products A) = tensor_one ` range (products b)" unfolding image_image by (simp add: products_def b(2) p fun_eq_iff case_prod_unfold)
    thus ?thesis unfolding operator_system_def by (simp only: t.span_image)
  qed
  thus ?thesis using b(1) W(2) kraus_map_after[of W "\<lambda>i. tensor_one (b i)" A, OF W(1)] by blast
qed

end

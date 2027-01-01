theory Equal_Gram_Matrices
  imports Finite_Test
begin

section \<open>Vectors with equal Gram matrices\<close>

lemma cinner_plus: "cinner (a + b) c = cinner a c + cinner b c" "cinner c (a + b) = cinner c a + cinner c b"
  by (simp_all add: cinner_def sum.distrib algebra_simps)

lemma cinner_zero [simp]: "cinner 0 a = 0" "cinner a 0 = 0"
  by (simp_all add: cinner_def)

lemma inner_Re_cinner: "a \<bullet> b = Re (cinner a b)" for a b :: "complex ^ 'd::finite"
  by (simp add: cinner_def inner_vec_def inner_complex_def)

lemma cinner_zero_flip: "cinner a b = 0 \<Longrightarrow> cinner b a = 0"
  by (subst cinner_commute) simp

lemma cinner_outer: "outer u v *v w = cinner v w *s u"
  by (simp add: outer_def matrix_vector_mult_def cinner_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)

lemma matrix_vector_scale: "W *v (a *s x) = a *s (W *v x)" for W :: "complex ^ 'd::finite ^ 'e::finite"
  by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)

text \<open>A vector outside the complex span of a set has a component orthogonal to the set.\<close>

lemma orthogonal_component:
  fixes a :: "complex ^ 'd::finite"
  assumes "a \<notin> vec.span X"
  shows "\<exists>q. (\<forall>x\<in>X. cinner q x = 0) \<and> cinner q a = 1"
proof -
  let ?S = "vec.span X"
  have i: "c *\<^sub>R v = of_real c *s v" for c and v :: "complex ^ 'd" by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
  have "subspace ?S" unfolding subspace_def i by (simp add: vec.span_zero vec.span_add vec.span_scale)
  hence sp: "span ?S = ?S" by (simp add: span_eq_iff)
  obtain p q where p: "p \<in> span ?S" and q: "\<And>w. w \<in> span ?S \<Longrightarrow> orthogonal q w" and a: "a = p + q"
    using orthogonal_subspace_decomp_exists[of ?S a] by blast
  have z: "cinner q w = 0" if w: "w \<in> ?S" for w
  proof -
    have "\<i> *s w \<in> ?S" using w by (rule vec.span_scale)
    hence "Re (cinner q w) = 0" "Re (cinner q (\<i> *s w)) = 0" using q[of w] q[of "\<i> *s w"] w unfolding sp orthogonal_def inner_Re_cinner by simp_all
    thus ?thesis unfolding cinner_scale_right by (simp add: complex_eq_iff)
  qed
  have "q \<noteq> 0" using assms p unfolding a sp by auto
  hence n: "cinner q q \<noteq> 0" by (simp add: cinner_self_zero)
  have qa: "cinner q a = cinner q q" using z[of p] p unfolding a sp cinner_plus by simp
  let ?r = "(1 / cnj (cinner q q)) *s q"
  have "cinner ?r x = 0" if "x \<in> X" for x unfolding cinner_scale_left using z[OF vec.span_base[OF that]] by simp
  moreover have "cinner ?r a = 1" unfolding cinner_scale_left qa using n by simp
  ultimately show ?thesis by blast
qed

lemma span_pairing:
  fixes W :: "complex ^ 'd::finite ^ 'e::finite"
  assumes "u \<in> vec.span X" and "\<And>x. x \<in> X \<Longrightarrow> cinner (W *v x) c = cinner x b"
  shows "cinner (W *v u) c = cinner u b"
  using assms(1)
proof (induction rule: vec.span_induct_alt)
  case (step a x y)
  thus ?case by (simp add: matrix_vector_right_distrib matrix_vector_scale cinner_plus cinner_scale_left assms(2))
qed simp

theorem equal_gram_matrices:
  fixes x :: "'i::finite \<Rightarrow> complex ^ 'd::finite" and y :: "'i \<Rightarrow> complex ^ 'e::finite"
  assumes G: "\<And>i j. cinner (y i) (y j) = cinner (x i) (x j)"
  shows "\<exists>W :: complex ^ 'd ^ 'e. (\<forall>i. W *v x i = y i) \<and> (\<forall>u\<in>vec.span (range x). \<forall>v\<in>vec.span (range x). cinner (W *v u) (W *v v) = cinner u v)"
proof -
  have iso: "cinner (W *v u) (W *v v) = cinner u v" if W: "\<forall>i\<in>I. W *v x i = y i" and uv: "u \<in> vec.span (x ` I)" "v \<in> vec.span (x ` I)" for W :: "complex ^ 'd ^ 'e" and I u v
  proof (rule span_pairing[OF uv(1)])
    fix a assume "a \<in> x ` I"
    then obtain i where i: "i \<in> I" "a = x i" by blast
    have "cinner (W *v v) (y i) = cinner v (x i)" by (rule span_pairing[OF uv(2)]) (use W G in auto)
    hence "cinner (y i) (W *v v) = cinner (x i) v" using cinner_commute[of "y i" "W *v v"] cinner_commute[of "x i" v] by simp
    thus "cinner (W *v a) (W *v v) = cinner a v" using W i by simp
  qed
  have "finite I \<Longrightarrow> \<exists>W :: complex ^ 'd ^ 'e. \<forall>i\<in>I. W *v x i = y i" for I
  proof (induction I rule: finite_induct)
    case (insert k I)
    then obtain W :: "complex ^ 'd ^ 'e" where W: "\<forall>i\<in>I. W *v x i = y i" by blast
    show ?case
    proof (cases "x k \<in> vec.span (x ` I)")
      case True
      have "cinner (W *v x k) (W *v x k) = cinner (x k) (x k)" by (rule iso[OF W True True])
      moreover have "cinner (W *v x k) (y k) = cinner (x k) (x k)" by (rule span_pairing[OF True]) (use W G in auto)
      moreover from this have "cinner (y k) (W *v x k) = cinner (x k) (x k)" using cinner_commute[of "y k" "W *v x k"] cinner_commute[of "x k" "x k"] by simp
      ultimately have "cinner (W *v x k - y k) (W *v x k - y k) = 0" unfolding cinner_diff by (simp add: G)
      hence "W *v x k = y k" by (simp add: cinner_self_zero)
      thus ?thesis using W by blast
    next
      case False
      obtain q where q: "\<forall>u\<in>x ` I. cinner q u = 0" "cinner q (x k) = 1" using orthogonal_component[OF False] by blast
      define z where "z = y k - W *v x k"
      define R :: "complex ^ 'd ^ 'e" where "R = (\<chi> i j. z $ i * cnj (q $ j))"
      have R: "R *v u = cinner q u *s z" for u
        by (simp add: R_def matrix_vector_mult_def cinner_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)
      have "(W + R) *v x i = y i" if "i \<in> insert k I" for i
        using that W q by (auto simp: matrix_vector_mult_add_rdistrib R z_def)
      thus ?thesis by blast
    qed
  qed simp
  from this[of UNIV] obtain W :: "complex ^ 'd ^ 'e" where W: "\<forall>i\<in>UNIV. W *v x i = y i" by auto
  show ?thesis using W iso[OF W] by blast
qed

end

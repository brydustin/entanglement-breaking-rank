theory Small_Output_Dimension
  imports Scalar_Operator_Systems
begin

section \<open>Scalar operator systems and small output dimension\<close>

lemma two_isometries_need_room:
  fixes M N :: "complex ^ 'd::finite ^ 'r::finite"
  assumes M: "adj M ** M = mscale a (mat 1)" "a \<noteq> 0" and N: "adj N ** N = mscale b (mat 1)" "b \<noteq> 0" and o: "adj M ** N = 0"
  shows "2 * CARD('d) \<le> CARD('r)"
proof -
  define g where "g u = M *v fst u + N *v snd u" for u :: "(complex ^ 'd) \<times> (complex ^ 'd)"
  have l: "linear g"
  proof (rule linearI)
    show "g (u + v) = g u + g v" for u v by (simp add: g_def matrix_vector_right_distrib)
    show "g (r *\<^sub>R u) = r *\<^sub>R g u" for r u
    proof -
      have "W *v (r *\<^sub>R x) = r *\<^sub>R (W *v x)" for W :: "complex ^ 'd ^ 'r" and x by (rule linear_cmul[OF matrix_vector_mul_linear])
      thus ?thesis by (simp add: g_def scaleR_right_distrib)
    qed
  qed
  have sv: "mscale c (mat 1) *v x = c *s x" for c and x :: "complex ^ 'd" by (simp add: mscale_vector)
  have o': "adj N ** M = 0" using arg_cong[OF o, of adj] by (simp add: adj_mult) (simp add: adj_def vec_eq_iff)
  have "u = 0" if z: "g u = 0" for u
  proof -
    have "adj M *v g u = a *s fst u" unfolding g_def matrix_vector_right_distrib matrix_vector_mul_assoc M(1) o sv by simp
    hence 1: "fst u = 0" using z M(2) by simp
    have "adj N *v g u = b *s snd u" unfolding g_def matrix_vector_right_distrib matrix_vector_mul_assoc N(1) o' sv by simp
    hence "snd u = 0" using z N(2) by simp
    thus ?thesis using 1 by (simp add: prod_eq_iff)
  qed
  hence "inj g" using l by (simp add: linear_injective_0)
  hence "dim (range g) = DIM((complex ^ 'd) \<times> (complex ^ 'd))" using dim_image_eq[OF l, of UNIV] by (simp add: inj_on_subset)
  moreover have "dim (range g) \<le> DIM(complex ^ 'r)" by (rule dim_subset_UNIV)
  ultimately show ?thesis by simp
qed

theorem scalar_system_isometry:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
  assumes ch: "channel A" and small: "CARD('r) < 2 * CARD('d)"
  shows "operator_system A = mspace.span {mat 1} \<longleftrightarrow> (\<exists>V :: complex ^ 'd ^ 'r. adj V ** V = mat 1 \<and> (\<forall>X. kraus_map A X = V ** X ** adj V))"
proof
  assume "operator_system A = mspace.span {mat 1}"
  then obtain c where c: "\<And>i j. adj (A i) ** A j = mscale (c i j) (mat 1)" using scalar_products by blast
  obtain z :: 'd where True by blast
  have ent: "c i j = (\<Sum>r\<in>UNIV. cnj (A i $ r $ z) * A j $ r $ z)" for i j
    using arg_cong[OF c[of i j], of "\<lambda>M. M $ z $ z"] by (simp add: matrix_matrix_mult_def adj_def mat_def)
  have s1: "(\<Sum>i\<in>UNIV. c i i) = 1"
  proof -
    have "(\<Sum>i\<in>UNIV. c i i) = (\<Sum>i\<in>UNIV. adj (A i) ** A i) $ z $ z" by (simp add: c mat_def)
    thus ?thesis using ch unfolding channel_def by (simp only: mat_def vec_lambda_beta if_True simp_thms)
  qed
  have "\<exists>i. c i i \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    thus False using s1 by simp
  qed
  then obtain i where i: "c i i \<noteq> 0" by blast
  have cr: "c i i = of_real (\<Sum>r\<in>UNIV. (cmod (A i $ r $ z))\<^sup>2)" unfolding ent of_real_sum
    by (intro sum.cong refl) (simp only: complex_norm_square mult.commute)
  define t where "t = (\<Sum>r\<in>UNIV. (cmod (A i $ r $ z))\<^sup>2)"
  have t: "t > 0" "c i i = of_real t"
  proof -
    show "c i i = of_real t" using cr by (simp only: t_def)
    hence "t \<noteq> 0" using i by auto
    moreover have "t \<ge> 0" unfolding t_def by (intro sum_nonneg) simp
    ultimately show "t > 0" by linarith
  qed
  have Aj: "A j = mscale (c i j / c i i) (A i)" for j
  proof -
    define a where "a = c i j / c i i"
    define N where "N = A j + mscale (- a) (A i)"
    have m: "adj X ** (Y + mscale b Z) = adj X ** Y + mscale b (adj X ** Z)" "adj (Y + mscale b Z) ** X = adj Y ** X + mscale (cnj b) (adj Z ** X)" for X Y Z :: "complex ^ 'd ^ 'r" and b
      by (simp_all add: matrix_matrix_mult_def adj_def vec_eq_iff sum.distrib sum_distrib_left algebra_simps)
    have "adj (A i) ** N = 0" unfolding N_def m c using i by (simp add: a_def vec_eq_iff)
    moreover have "\<exists>b. adj N ** N = mscale b (mat 1)"
    proof -
      have "adj N ** N = mscale (c j j + (- a) * c j i + cnj (- a) * (c i j + (- a) * c i i)) (mat 1)"
        unfolding N_def m c by (simp add: vec_eq_iff algebra_simps)
      thus ?thesis by blast
    qed
    then obtain b where b: "adj N ** N = mscale b (mat 1)" by blast
    ultimately have "b = 0" using two_isometries_need_room[OF c[of i i] i b] small by force
    hence "adj N ** N = 0" using b by (simp add: vec_eq_iff)
    hence "N = 0" using adj_mult_self_zero by blast
    thus ?thesis unfolding N_def a_def by (simp add: vec_eq_iff add_eq_0_iff)
  qed
  define s where "s = complex_of_real (1 / sqrt t)"
  have s2: "s * s * c i i = 1" "cnj s = s"
  proof -
    have "1 / sqrt t * (1 / sqrt t) * t = 1" using t(1) by simp
    hence "complex_of_real (1 / sqrt t * (1 / sqrt t) * t) = 1" by (simp only: of_real_1)
    thus "s * s * c i i = 1" unfolding s_def t(2) by (simp only: of_real_mult)
  qed (simp add: s_def)
  define V where "V = mscale s (A i)"
  have rs: "adj (mscale a X) ** mscale b Y = mscale (cnj a * b) (adj X ** Y)" "mscale a X ** Z ** adj (mscale a X) = mscale (a * cnj a) (X ** Z ** adj X)"
    for X Y :: "complex ^ 'd ^ 'r" and Z :: "complex ^ 'd ^ 'd" and a b
    by (simp_all add: matrix_matrix_mult_def adj_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)
  have VV: "adj V ** V = mat 1" unfolding V_def rs c using s2 by (simp add: vec_eq_iff mult.assoc)
  define b where "b j = c i j / c i i / s" for j
  have sn: "s \<noteq> 0" using s2 by auto
  have AV: "A j = mscale (b j) V" for j using Aj[of j] sn by (simp add: V_def b_def vec_eq_iff)
  have "(\<Sum>j\<in>UNIV. b j * cnj (b j)) = 1"
  proof -
    have "c j j = b j * cnj (b j)" for j
    proof -
      have "mscale (c j j) (mat 1 :: complex ^ 'd ^ 'd) = mscale (cnj (b j) * b j) (mat 1)" unfolding c[symmetric] AV rs VV ..
      from arg_cong[OF this, of "\<lambda>M. M $ z $ z"]
      have "c j j * (mat 1 :: complex ^ 'd ^ 'd) $ z $ z = (cnj (b j) * b j) * (mat 1 :: complex ^ 'd ^ 'd) $ z $ z" by (simp only: mscale_entry)
      moreover have "(mat 1 :: complex ^ 'd ^ 'd) $ z $ z = 1" by (simp add: mat_def)
      ultimately show ?thesis by (simp only: mult_1_right mult_1_left mult.commute[of _ "1 :: complex"] mult.commute[of "cnj (b j)"])
    qed
    thus ?thesis using s1 by simp
  qed
  moreover have "kraus_map A X = mscale (\<Sum>j\<in>UNIV. b j * cnj (b j)) (V ** X ** adj V)" for X
  proof -
    have "kraus_map A X = (\<Sum>j\<in>UNIV. mscale (b j * cnj (b j)) (V ** X ** adj V))" unfolding kraus_map_def by (subst AV, subst AV, simp only: rs)
    thus ?thesis by (simp add: vec_eq_iff sum_distrib_right)
  qed
  ultimately show "\<exists>V :: complex ^ 'd ^ 'r. adj V ** V = mat 1 \<and> (\<forall>X. kraus_map A X = V ** X ** adj V)" using VV by (intro exI[of _ V]) (simp add: vec_eq_iff)
next
  assume "\<exists>V :: complex ^ 'd ^ 'r. adj V ** V = mat 1 \<and> (\<forall>X. kraus_map A X = V ** X ** adj V)"
  then obtain V :: "complex ^ 'd ^ 'r" where V: "adj V ** V = mat 1" "\<And>X. kraus_map A X = V ** X ** adj V" by blast
  have o: "F ** outer w w ** adj F = outer (F *v w) (F *v w)" for F :: "complex ^ 'd ^ 'r" and w
    by (simp add: matrix_matrix_mult_def outer_def adj_def matrix_vector_mult_def vec_eq_iff sum_distrib_left sum_distrib_right mult_ac)
  have rng: "\<exists>a. A k *v w = a *s (V *v w)" for k w
  proof -
    have "kraus_map A (outer w w) = (\<Sum>i\<in>UNIV. outer (A i *v w) (A i *v w))" unfolding kraus_map_def o ..
    then obtain u where "kraus_map A (outer w w) *v u = A k *v w" using in_range_of_outer_sum[of "\<lambda>i. A i *v w" k] by auto
    hence "A k *v w = cinner (V *v w) u *s (V *v w)" unfolding V(2) o cinner_outer ..
    thus ?thesis by blast
  qed
  have iso: "cinner (V *v x) (V *v y) = cinner x y" for x y using cinner_through_product[of x "\<lambda>_ :: unit. V" "()" "()" y] V(1) by simp
  have "\<exists>c. adj (A i) ** A j = mscale c (mat 1)" for i j
  proof (rule scalar_from_orthogonal_pairs)
    fix x y :: "complex ^ 'd" assume xy: "cinner x y = 0"
    obtain a b where "A i *v x = a *s (V *v x)" "A j *v y = b *s (V *v y)" using rng by meson
    hence "cinner (A i *v x) (A j *v y) = 0" by (simp add: cinner_scale_left cinner_scale_right iso xy)
    thus "cinner x ((adj (A i) ** A j) *v y) = 0" unfolding cinner_through_product .
  qed
  then obtain c where c: "\<And>i j. adj (A i) ** A j = mscale (c i j) (mat 1)" by metis
  show "operator_system A = mspace.span {mat 1}"
  proof
    show "operator_system A \<subseteq> mspace.span {mat 1}" unfolding operator_system_def
      by (intro mspace.span_minimal) (auto simp: products_def c mspace.span_scale mspace.span_base)
    have "mat 1 = (\<Sum>i\<in>UNIV. products A (i, i))" using ch by (simp add: products_def channel_def)
    also have "\<dots> \<in> operator_system A" unfolding operator_system_def by (intro mspace.span_sum mspace.span_base rangeI)
    finally show "mspace.span {mat 1} \<subseteq> operator_system A" by (intro mspace.span_minimal) (simp_all add: operator_system_def)
  qed
qed

end

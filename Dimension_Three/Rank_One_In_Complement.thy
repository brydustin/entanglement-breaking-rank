theory Rank_One_In_Complement
  imports Singular_Combinations Three_Systems
begin

section \<open>A rank-one matrix in $N_1$\<close>

text \<open>In dimension three, if $S_1\ne S_2$ and $S_3\ne M_3$, then $N_1$ contains a matrix $xy^*\ne0$.\<close>

lemma perp_exists: "\<exists>y. y \<noteq> 0 \<and> cinner u y = 0 \<and> cinner v y = 0" for u v :: "complex ^ 3"
proof -
  obtain n m :: "complex ^ 3" where nm: "n \<noteq> 0" "\<And>c. m \<noteq> c *s n" "(\<exists>c. u = c *s n) \<and> (\<exists>c d. v = c *s n + d *s m)"
  proof (cases "u = 0")
    case u0: True
    have a: "axis 1 1 \<noteq> (0 :: complex ^ 3)" "axis 2 1 \<noteq> c *s (axis 1 1 :: complex ^ 3)" for c by (simp_all add: vec_eq_iff axis_def forall_3)
    show ?thesis
    proof (cases "v = 0")
      case True thus ?thesis using that[of "axis 1 1" "axis 2 1"] a u0 by (metis add.right_neutral vec.scale_zero_left)
    next
      case False
      then obtain w where "\<And>c. w \<noteq> c *s v"
      proof -
        have "\<exists>w. \<forall>c. w \<noteq> c *s v"
        proof (rule ccontr)
          assume "\<not> ?thesis"
          then obtain c d where c: "axis 1 1 = c *s v" "axis 2 1 = d *s v" by metis
          have "c \<noteq> 0" using c(1) a(1) by auto
          hence "axis 2 1 = (d / c) *s (axis 1 1 :: complex ^ 3)" unfolding c by simp
          thus False using a(2) by blast
        qed
        thus ?thesis using that by blast
      qed
      thus ?thesis using that[of v w] False u0 by (metis add.right_neutral vec.scale_one vec.scale_zero_left)
    qed
  next
    case u0: False
    show ?thesis
    proof (cases "\<exists>c. v = c *s u")
      case False thus ?thesis using that[of u v] u0 by (metis add.left_neutral vec.scale_one vec.scale_zero_left)
    next
      case True
      then obtain c where c: "v = c *s u" by blast
      have "\<exists>w. \<forall>c. w \<noteq> c *s u"
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then obtain c d where c: "axis 1 1 = c *s u" "axis 2 1 = d *s u" by metis
        have a: "axis 1 1 \<noteq> (0 :: complex ^ 3)" "axis 2 1 \<noteq> k *s (axis 1 1 :: complex ^ 3)" for k by (simp_all add: vec_eq_iff axis_def forall_3)
        have "c \<noteq> 0" using c(1) a(1) by auto
        hence "axis 2 1 = (d / c) *s (axis 1 1 :: complex ^ 3)" unfolding c by simp
        thus False using a(2) by blast
      qed
      then obtain w where "\<And>c. w \<noteq> c *s u" by blast
      thus ?thesis using that[of u w] u0 c by (metis add.right_neutral vec.scale_one vec.scale_zero_left)
    qed
  qed
  obtain w where w: "cinner w w = 1" "cinner n w = 0" "cinner m w = 0" using common_perp[OF nm(1,2)] by blast
  have "w \<noteq> 0" using w(1) by auto
  moreover have "cinner u w = 0" "cinner v w = 0" using nm(3) w(2,3) by (auto simp: cinner_plus cinner_scale_left)
  ultimately show ?thesis by blast
qed

lemma range_in_line:
  fixes N :: "complex ^ 3 ^ 3"
  assumes "\<And>v. N *v v = cinner w (N *v v) *s w"
  shows "N = outer w (adj N *v w)"
proof -
  have "N *v v = outer w (adj N *v w) *v v" for v
  proof -
    have "outer w (adj N *v w) *v v = cinner (adj N *v w) v *s w" by (simp add: outer_def matrix_vector_mult_def cinner_def vec_eq_iff sum_distrib_left mult_ac)
    thus ?thesis unfolding cinner_adj_left using assms[of v] by simp
  qed
  thus ?thesis by (simp add: matrix_eq)
qed

lemma kernel_plane:
  fixes N :: "complex ^ 3 ^ 3"
  assumes c: "c \<noteq> 0" "\<And>k. c' \<noteq> k *s c" and N: "N *v c = 0" "N *v c' = 0"
  shows "\<exists>u w. N = outer u w"
proof -
  obtain w where w: "\<And>v. cinner c v = 0 \<and> cinner c' v = 0 \<Longrightarrow> v = cinner w v *s w" using common_perp[OF c] by blast
  have "adj N *v v = cinner w (adj N *v v) *s w" for v
  proof (rule w)
    have "cinner (adj N *v v) c = 0" "cinner (adj N *v v) c' = 0" unfolding cinner_adj_left N by simp_all
    thus "cinner c (adj N *v v) = 0 \<and> cinner c' (adj N *v v) = 0" by (metis cinner_commute complex_cnj_zero)
  qed
  from range_in_line[OF this] have "adj N = outer w (adj (adj N) *v w)" .
  hence "N = adj (outer w (adj (adj N) *v w))" using adj_adj by metis
  thus ?thesis unfolding adj_outer by blast
qed

text \<open>The case of at most two independent Kraus operators.\<close>

lemma separated_if_two_operators:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "\<And>L. L \<in> kraus_space A \<Longrightarrow> \<exists>a b. L = mscale a M + mscale b N"
  shows "\<exists>x y. x \<noteq> 0 \<and> y \<noteq> 0 \<and> separated A x y"
proof -
  obtain a b x where ab: "a \<noteq> 0 \<or> b \<noteq> 0" and x: "x \<noteq> 0" "a *s (M *v x) + b *s (N *v x) = 0" by (rule singular_kernel)
  obtain w where w: "\<exists>c. M *v x = c *s w" "\<exists>c. N *v x = c *s w"
  proof (cases "a = 0")
    case True
    hence "N *v x = 0" using ab x(2) by simp
    thus ?thesis using that[of "M *v x"] by (metis vec.scale_one vec.scale_zero_left)
  next
    case False
    have "M *v x = (- b / a) *s (N *v x)"
    proof -
      have "a * (M *v x) $ i = - (b * (N *v x) $ i)" for i using arg_cong[OF x(2), of "\<lambda>v. v $ i"] by (simp add: eq_neg_iff_add_eq_0)
      thus ?thesis using False by (simp add: vec_eq_iff field_simps)
    qed
    thus ?thesis using that[of "N *v x"] by (metis vec.scale_one)
  qed
  obtain y where y: "y \<noteq> 0" "cinner (adj M *v w) y = 0" "cinner (adj N *v w) y = 0" using perp_exists by blast
  have "cinner (L *v x) (L' *v y) = 0" if LK: "L \<in> kraus_space A" "L' \<in> kraus_space A" for L L'
  proof -
    obtain c d where L: "L = mscale c M + mscale d N" using K[OF LK(1)] by blast
    obtain c' d' where L': "L' = mscale c' M + mscale d' N" using K[OF LK(2)] by blast
    obtain e e' where e: "M *v x = e *s w" "N *v x = e' *s w" using w by blast
    have "cinner w (M *v y) = 0" "cinner w (N *v y) = 0" using y(2,3) unfolding cinner_adj_left .
    thus ?thesis unfolding L L' by (simp add: matrix_vector_linear e cinner_plus cinner_scale_left cinner_scale_right)
  qed
  thus ?thesis using x(1) y(1) unfolding separated_def by blast
qed

text \<open>A rank-one Kraus operator and an invertible $W\in N_2$.\<close>

lemma separated_if_rank_one_operator:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and W: "W \<in> complement A 2" "\<And>v. W *v v = 0 \<Longrightarrow> v = 0" and st: "outer s t \<in> kraus_space A" "outer s t \<noteq> 0"
  shows "\<exists>x y. x \<noteq> 0 \<and> y \<noteq> 0 \<and> separated A x y"
proof -
  have s: "s \<noteq> 0" and t: "t \<noteq> 0" using st(2) by (auto simp: outer_def vec_eq_iff)
  let ?c = "adj W *v t"
  have "?c \<noteq> 0"
  proof
    assume "?c = 0"
    have "surj ((*v) W)" using W(2) matrix_left_invertible_ker[of W] matrix_left_right_inverse[of _ W] matrix_right_invertible_surjective[of W] by metis
    then obtain v where "W *v v = t" by (metis surjD)
    hence "cinner t t = cinner ?c v" unfolding cinner_adj_left by simp
    thus False using \<open>?c = 0\<close> t by (simp add: cinner_self_norm)
  qed
  then obtain B where B: "B \<in> kraus_space A" "B *v ?c \<noteq> 0" using no_common_kernel[OF ch, of ?c] by blast
  have W1: "W \<in> complement A (Suc 1)" using W(1) by (simp add: numeral_2_eq_2)
  have "outer s t ** W ** adj B = outer s (B *v ?c)"
    by (simp add: outer_def adj_def matrix_matrix_mult_def matrix_vector_mult_def vec_eq_iff sum_3 algebra_simps)
  hence "outer s (B *v ?c) \<in> complement A 1" using kraus_space_image[OF W1 st(1) B(1)] by simp
  thus ?thesis using s B(2) unfolding separated_iff by blast
qed

lemma separated_if_three_operators:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes W: "W \<in> complement A 2" "\<And>v. W *v v = 0 \<Longrightarrow> v = 0" "adj W = W"
    and no: "\<And>s t. outer s t \<in> kraus_space A \<Longrightarrow> outer s t = 0"
    and B: "B1 \<in> kraus_space A" "B2 \<in> kraus_space A" "B3 \<in> kraus_space A"
    and ind: "\<And>a b c. mscale a B1 + mscale b B2 + mscale c B3 = 0 \<Longrightarrow> a = 0 \<and> b = 0 \<and> c = 0"
  shows "\<exists>x y. x \<noteq> 0 \<and> y \<noteq> 0 \<and> separated A x y"
proof -
  obtain a b where ab: "a \<noteq> 0 \<or> b \<noteq> 0" "det (mscale a B1 + mscale b B2) = 0" using singular_combination by blast
  define S where "S = mscale a B1 + mscale b B2"
  have SK: "S \<in> kraus_space A" unfolding S_def by (intro kraus_space_add kraus_space_scale B)
  have S0: "S \<noteq> 0"
  proof
    assume "S = 0"
    hence "mscale a B1 + mscale b B2 + mscale 0 B3 = 0" unfolding S_def[symmetric] by (simp add: vec_eq_iff)
    thus False using ind ab(1) by blast
  qed
  have Sno: "S \<noteq> outer s t" for s t using no SK S0 by metis
  have "det (adj S) = cnj (det S)" by (simp add: det_3 adj_def)
  hence "det (adj S) = 0" using ab(2) unfolding S_def by simp
  then obtain n where n: "n \<noteq> 0" "adj S *v n = 0" using kernel_of_singular by blast
  have "\<exists>p1 p2. adj S *v p1 \<noteq> 0 \<and> (\<forall>c. adj S *v p2 \<noteq> c *s (adj S *v p1))"
  proof (rule ccontr)
    assume H: "\<not> ?thesis"
    have "\<exists>p1. adj S *v p1 \<noteq> 0"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      hence "adj S = 0" by (simp add: matrix_eq)
      hence "adj (adj S) = 0" by (simp add: adj_def vec_eq_iff)
      thus False using S0 by simp
    qed
    then obtain p1 where p1: "adj S *v p1 \<noteq> 0" by blast
    with H have l: "\<exists>c. adj S *v v = c *s (adj S *v p1)" for v by blast
    obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R (adj S *v p1)) (r *\<^sub>R (adj S *v p1)) = 1" using unit_multiple[OF p1] by blast
    define u where "u = of_real r *s (adj S *v p1)"
    have u: "cinner u u = 1" using r(2) unfolding u_def vec_scaleR .
    have "adj S *v v = cinner u (adj S *v v) *s u" for v
    proof -
      obtain c where c: "adj S *v v = c *s (adj S *v p1)" using l by blast
      have "adj S *v v = (c / of_real r) *s u" unfolding c u_def using r(1) by simp
      thus ?thesis by (simp add: cinner_scale_right u)
    qed
    from range_in_line[OF this] have "adj (adj S) = adj (outer u (adj (adj S) *v u))" by (rule arg_cong)
    thus False using Sno unfolding adj_outer adj_adj by blast
  qed
  then obtain p1 p2 where p: "adj S *v p1 \<noteq> 0" "\<And>c. adj S *v p2 \<noteq> c *s (adj S *v p1)" by blast
  define c1 c2 where "c1 = W *v (adj S *v p1)" and "c2 = W *v (adj S *v p2)"
  have c1: "c1 \<noteq> 0" using W(2) p(1) unfolding c1_def by blast
  have c2: "c2 \<noteq> k *s c1" for k
  proof
    assume "c2 = k *s c1"
    hence "W *v (adj S *v p2 - k *s (adj S *v p1)) = 0" unfolding c1_def c2_def matrix_vector_linear by simp
    from W(2)[OF this] show False using p(2)[of k] by simp
  qed
  define B where "B g = mscale (g $ 1) B1 + mscale (g $ 2) B2 + mscale (g $ 3) B3" for g :: "complex ^ 3"
  define M :: "complex ^ 3 \<Rightarrow> complex ^ 3 ^ 3" where "M c = (\<chi> i j. ((if j = 1 then B1 else if j = 2 then B2 else B3) *v c) $ i)" for c
  have MB: "M c *v g = B g *v c" for c g
    unfolding B_def matrix_vector_linear by (simp add: M_def matrix_vector_mult_def[of "\<chi> i j. _ i j"] vec_eq_iff sum_3 mult.commute)
  obtain e f g where ef: "e \<noteq> 0 \<or> f \<noteq> 0" and g: "g \<noteq> 0" "e *s (M c1 *v g) + f *s (M c2 *v g) = 0" by (rule singular_kernel)
  have BK: "B g \<in> kraus_space A" unfolding B_def by (intro kraus_space_add kraus_space_scale assms(5,6,7))
  have B0: "B g \<noteq> 0"
  proof
    assume "B g = 0"
    hence "g $ 1 = 0 \<and> g $ 2 = 0 \<and> g $ 3 = 0" using ind unfolding B_def by blast
    thus False using g(1) by (simp add: vec_eq_iff forall_3)
  qed
  define q where "q = e *s p1 + f *s p2"
  have q: "adj S *v q = e *s (adj S *v p1) + f *s (adj S *v p2)" unfolding q_def matrix_vector_linear ..
  have q0: "adj S *v q \<noteq> 0"
  proof
    assume z: "adj S *v q = 0"
    show False
    proof (cases "f = 0")
      case True
      thus False using z ef p(1) unfolding q by simp
    next
      case False
      have "adj S *v p2 = (- e / f) *s (adj S *v p1)"
      proof -
        have "f * (adj S *v p2) $ i = - (e * (adj S *v p1) $ i)" for i using arg_cong[OF z[unfolded q], of "\<lambda>v. v $ i"] by (simp add: eq_neg_iff_add_eq_0 add.commute)
        thus ?thesis using False by (simp add: vec_eq_iff field_simps)
      qed
      thus False using p(2) by blast
    qed
  qed
  have nq: "q \<noteq> c *s n" for c using q0 n(2) by (auto simp: matrix_vector_linear)
  have kq: "B g *v (W *v (adj S *v q)) = 0" using g(2) unfolding q matrix_vector_linear MB c1_def c2_def .
  define N where "N = S ** W ** adj (B g)"
  have Nv: "N *v v = S *v (W *v (adj (B g) *v v))" for v unfolding N_def by (simp only: matrix_vector_mul_assoc matrix_mul_assoc)
  have W1: "W \<in> complement A (Suc 1)" using W(1) by (simp add: numeral_2_eq_2)
  have N1: "N \<in> complement A 1" unfolding N_def by (rule kraus_space_image[OF W1 SK BK])
  obtain w where w: "\<And>v. cinner n v = 0 \<and> cinner q v = 0 \<Longrightarrow> v = cinner w v *s w" using common_perp[OF n(1) nq] by blast
  have "N *v v = cinner w (N *v v) *s w" for v
  proof (rule w, intro conjI)
    show "cinner n (N *v v) = 0" unfolding Nv cinner_adj_left[symmetric] n(2) by simp
    have "cinner q (N *v v) = cinner (B g *v (W *v (adj S *v q))) v"
      unfolding Nv by (metis cinner_adj_left W(3) adj_adj)
    thus "cinner q (N *v v) = 0" unfolding kq by simp
  qed
  from range_in_line[OF this] have N: "N = outer w (adj N *v w)" .
  have N0: "N \<noteq> 0"
  proof
    assume "N = 0"
    hence z: "S *v (W *v (adj (B g) *v v)) = 0" for v using Nv[of v] by simp
    have k: "B g *v (W *v (adj S *v u)) = 0" for u
    proof -
      have "cinner (B g *v (W *v (adj S *v u))) v = cinner u (S *v (W *v (adj (B g) *v v)))" for v by (metis cinner_adj_left W(3) adj_adj)
      hence "cinner (B g *v (W *v (adj S *v u))) (B g *v (W *v (adj S *v u))) = 0" unfolding z by simp
      thus ?thesis by (simp add: cinner_self_norm)
    qed
    obtain s t where "B g = outer s t" using kernel_plane[OF c1 c2, of "B g"] k unfolding c1_def c2_def by blast
    thus False using no BK B0 by metis
  qed
  hence "w \<noteq> 0" "adj N *v w \<noteq> 0" using N by (auto simp: outer_def vec_eq_iff)
  moreover have "separated A w (adj N *v w)" using N1 N separated_iff by metis
  ultimately show ?thesis by blast
qed

theorem rank_one_in_complement:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and n: "power_system A 1 \<noteq> power_system A 2" and u: "power_system A 3 \<noteq> UNIV"
  shows "\<exists>x y. x \<noteq> 0 \<and> y \<noteq> 0 \<and> outer x y \<in> complement A 1"
proof (cases "reducible A")
  case True
  then obtain u where u: "u \<noteq> 0" "\<And>v. cinner u v = 0 \<Longrightarrow> separated A u v" unfolding reducible_def by blast
  obtain y where "y \<noteq> 0" "cinner u y = 0" using perp_exists[of u u] by blast
  thus ?thesis unfolding separated_iff using u by blast
next
  case False
  have d: "complement A 3 \<subseteq> complement A 2" "complement A 2 \<subseteq> complement A 1" by (rule complement_decreasing[OF ch], simp)+
  have c3: "\<not> complement A 3 \<subseteq> {0}" using u complement_zero[of A 3] mspace.subspace_0[OF subspace_perp, of "power_system A 3"] by blast
  have "mspace.subspace {0 :: complex ^ 3 ^ 3}" by (rule mspace.subspace_single_0)
  from hermitian_element[OF subspace_perp perp_power_system_adj this c3] obtain W where W: "W \<in> complement A 3" "adj W = W" "W \<noteq> 0" by blast
  show ?thesis
  proof (cases "\<exists>v. v \<noteq> 0 \<and> W *v v = 0")
    case True
    then obtain v where v: "v \<noteq> 0" "W *v v = 0" by blast
    obtain a b r where r: "r \<noteq> 0" and ab: "cinner a a = 1" "cinner b b = 1" "cinner a b = 0" and Wab: "W = mscale r (outer a a - outer b b)"
      using difference_of_projections[OF W(3,2) complement_traceless[OF ch W(1)] v] by blast
    have "mscale (1 / r) W \<in> complement A 3" by (rule mspace.subspace_scale[OF subspace_perp W(1)])
    hence D: "outer a a - outer b b \<in> complement A 3" using r unfolding Wab by (simp add: mspace.scale_scale)
    have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using ab by auto
    have "complement A 2 \<noteq> complement A 1" unfolding complement_eq using n by simp
    hence act: "active A" unfolding active_def using ch False c3 d by blast
    obtain x y x' y' where l: "permuted_lines A x y x' y'" "outer x y \<in> complement A 2"
      using permuted_lines_exist[OF act a0 b0 orthogonal_nonparallel[OF ab(3) b0] D] by blast
    have "x \<noteq> 0" "y \<noteq> 0" using l(1) unfolding permuted_lines_def by auto
    thus ?thesis using l(2) d by blast
  next
    case F: False
    hence inj: "\<And>v. W *v v = 0 \<Longrightarrow> v = 0" by blast
    have W2: "W \<in> complement A 2" using W(1) d by blast
    have "\<exists>x y. x \<noteq> 0 \<and> y \<noteq> 0 \<and> separated A x y"
    proof (cases "\<exists>s t. outer s t \<in> kraus_space A \<and> outer s t \<noteq> 0")
      case True thus ?thesis using separated_if_rank_one_operator[OF ch W2 inj] by blast
    next
      case no: False
      show ?thesis
      proof (cases "\<exists>M N. \<forall>L\<in>kraus_space A. \<exists>a b. L = mscale a M + mscale b N")
        case True thus ?thesis using separated_if_two_operators[of A] by blast
      next
        case three: False
        have z: "mscale a M + mscale 0 N = mscale a M" "mscale 0 M = 0" "mscale a 0 = 0" for a and M N :: "complex ^ 3 ^ 3" by (simp_all add: vec_eq_iff)
        have "\<exists>M\<in>kraus_space A. M \<noteq> 0" using three z by metis
        then obtain M where M: "M \<in> kraus_space A" "M \<noteq> 0" by blast
        have "\<exists>N\<in>kraus_space A. \<forall>a. N \<noteq> mscale a M" using three z(1) by metis
        then obtain N where N: "N \<in> kraus_space A" "\<And>a. N \<noteq> mscale a M" by blast
        obtain L where L: "L \<in> kraus_space A" "\<And>a b. L \<noteq> mscale a M + mscale b N" using three by blast
        have "a = 0 \<and> b = 0 \<and> c = 0" if e: "mscale a M + mscale b N + mscale c L = 0" for a b c
        proof -
          have en: "a * M $ i $ j + b * N $ i $ j + c * L $ i $ j = 0" for i j using arg_cong[OF e, of "\<lambda>X. X $ i $ j"] by simp
          have c: "c = 0"
          proof (rule ccontr)
            assume c: "c \<noteq> 0"
            have "L $ i $ j = - a / c * M $ i $ j + - b / c * N $ i $ j" for i j
            proof -
              have "c * L $ i $ j = - a * M $ i $ j + - b * N $ i $ j" using en[of i j] by algebra
              thus ?thesis using c by (simp add: field_simps)
            qed
            hence "L = mscale (- a / c) M + mscale (- b / c) N" by (simp add: vec_eq_iff)
            thus False using L(2) by blast
          qed
          have b: "b = 0"
          proof (rule ccontr)
            assume b: "b \<noteq> 0"
            have "N $ i $ j = - a / b * M $ i $ j" for i j
            proof -
              have "b * N $ i $ j = - a * M $ i $ j" using en[of i j] unfolding c by algebra
              thus ?thesis using b by (simp add: field_simps)
            qed
            hence "N = mscale (- a / b) M" by (simp add: vec_eq_iff)
            thus False using N(2) by blast
          qed
          have "a = 0"
          proof (rule ccontr)
            assume "a \<noteq> 0"
            hence "M $ i $ j = 0" for i j using en[of i j] unfolding b c by simp
            thus False using M(2) by (simp add: vec_eq_iff)
          qed
          thus ?thesis using b c by blast
        qed
        thus ?thesis using separated_if_three_operators[OF W2 inj W(2) _ M(1) N(1) L(1)] no by blast
      qed
    qed
    thus ?thesis unfolding separated_iff .
  qed
qed

end

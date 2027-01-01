theory Permuted_Lines
  imports Different_Planes
begin

section \<open>Two lines that the channel permutes\<close>

lemma two_by_two_eigenvector: "\<exists>l s t. (s \<noteq> 0 \<or> t \<noteq> 0) \<and> a * s + b * t = l * s \<and> c * s + d * t = l * t" for a b c d :: complex
proof (cases "b = 0")
  case True thus ?thesis by (intro exI[of _ d] exI[of _ 0] exI[of _ 1]) simp
next
  case False
  define r where "r = csqrt ((a - d)\<^sup>2 + 4 * b * c)"
  have r: "r * r = (a - d)\<^sup>2 + 4 * b * c" unfolding r_def power2_eq_square[symmetric] by simp
  define l where "l = (a + d + r) / 2"
  have "(l - a) * (l - d) = b * c" using r by (simp add: l_def field_simps power2_eq_square)
  hence "c * b + d * (l - a) = l * (l - a)" by (simp add: algebra_simps)
  thus ?thesis using False by (intro exI[of _ l] exI[of _ b] exI[of _ "l - a"]) (simp add: algebra_simps)
qed

lemma plane_basis:
  fixes n :: "complex ^ 3"
  assumes n: "n \<noteq> 0" and x: "cinner x x = 1" "cinner n x = 0"
  shows "\<exists>y. cinner y y = 1 \<and> cinner n y = 0 \<and> cinner x y = 0 \<and> (\<forall>v. cinner n v = 0 \<longrightarrow> v = cinner x v *s x + cinner y v *s y)"
proof -
  have "x \<noteq> 0" using x(1) by auto
  hence "x \<noteq> c *s n" for c by (rule orthogonal_nonparallel[OF x(2)])
  then obtain y where y: "cinner y y = 1" "cinner n y = 0" "cinner x y = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> cinner x v = 0 \<Longrightarrow> v = cinner y v *s y"
    using common_perp[OF n] by blast
  have "v = cinner x v *s x + cinner y v *s y" if v: "cinner n v = 0" for v
  proof -
    let ?v = "v - cinner x v *s x"
    have "cinner n ?v = 0" "cinner x ?v = 0" by (simp_all add: cinner_diff cinner_scale_right v x)
    hence "?v = cinner y ?v *s y" by (rule y(4))
    moreover have "cinner y ?v = cinner y v" using cinner_zero_flip[OF y(3)] by (simp add: cinner_diff cinner_scale_right)
    ultimately have "?v = cinner y v *s y" by simp
    thus ?thesis by (metis add.commute diff_add_cancel)
  qed
  thus ?thesis using y(1-3) by blast
qed

lemma unit_in_plane:
  fixes n :: "complex ^ 3"
  assumes n: "n \<noteq> 0"
  shows "\<exists>x. cinner x x = 1 \<and> cinner n x = 0"
proof -
  have "\<exists>m. \<forall>c. m \<noteq> c *s n"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence h: "\<And>m. \<exists>c. m = c *s n" by blast
    obtain c d where c: "axis 1 1 = c *s n" "axis 2 1 = d *s n" using h by blast
    have "c * n $ 1 = 1" "c * n $ 2 = 0" "d * n $ 2 = 1"
      using arg_cong[OF c(1), of "\<lambda>v. v $ 1"] arg_cong[OF c(1), of "\<lambda>v. v $ 2"] arg_cong[OF c(2), of "\<lambda>v. v $ 2"] by (simp_all add: axis_def)
    thus False by auto
  qed
  then obtain m where "\<And>c. m \<noteq> c *s n" by blast
  thus ?thesis using common_perp[OF n] by blast
qed

lemma pure_pair_in_plane:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and ab: "a \<noteq> 0" "b \<noteq> 0" "\<And>c. b \<noteq> c *s a" and D: "outer a a - outer b b \<in> complement A 3"
  shows "\<exists>n x y x' y' p q. n \<noteq> 0 \<and> cinner x x = 1 \<and> cinner y y = 1 \<and> cinner x y = 0 \<and> cinner n x = 0 \<and> cinner n y = 0 \<and>
    (\<forall>v. cinner n v = 0 \<longrightarrow> v = cinner x v *s x + cinner y v *s y) \<and> outer x y \<in> complement A 2 \<and>
    pure_image A x x' \<and> pure_image A y y' \<and> pure_image A p x \<and> pure_image A q y"
proof -
  note ch = activeD(1)[OF act] and irr = activeD(2)[OF act]
  obtain n m where n: "n \<noteq> 0" "m \<noteq> 0" "\<And>v. v \<in> image_of A a \<longleftrightarrow> cinner n v = 0" "\<And>v M. v \<in> image_of A a \<Longrightarrow> M \<in> kraus_space A \<Longrightarrow> cinner m (M *v v) = 0"
    using image_planes[OF act ab(1,3) D] by blast
  note same = image_planes_equal[OF act ab D]
  obtain U :: "complex ^ 3 ^ 3" where U: "\<And>M. M \<in> kraus_space A \<Longrightarrow> U *v (M *v a) = M *v b"
    and iso: "\<And>p q. p \<in> image_of A a \<Longrightarrow> q \<in> image_of A a \<Longrightarrow> cinner (U *v p) (U *v q) = cinner p q"
    and F: "\<And>p q. p \<in> image_of A a \<Longrightarrow> q \<in> image_of A a \<Longrightarrow> outer p q - outer (U *v p) (U *v q) \<in> complement A 2"
    using image_isometry[OF ch D] by blast
  have UL: "cinner n (U *v v) = 0" if "cinner n v = 0" for v
  proof -
    have "U *v v \<in> image_of A b" using that U unfolding n(3)[symmetric] by (auto simp: image_of_def)
    thus ?thesis unfolding same[symmetric] n(3) .
  qed
  obtain e1 where e1: "cinner e1 e1 = 1" "cinner n e1 = 0" using unit_in_plane[OF n(1)] by blast
  obtain e2 where e2: "cinner e2 e2 = 1" "cinner n e2 = 0" "cinner e1 e2 = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> v = cinner e1 v *s e1 + cinner e2 v *s e2"
    using plane_basis[OF n(1) e1] by blast
  have e21: "cinner e2 e1 = 0" by (rule cinner_zero_flip[OF e2(3)])
  obtain l s t where lst: "s \<noteq> 0 \<or> t \<noteq> 0" "cinner e1 (U *v e1) * s + cinner e1 (U *v e2) * t = l * s" "cinner e2 (U *v e1) * s + cinner e2 (U *v e2) * t = l * t"
    using two_by_two_eigenvector[of "cinner e1 (U *v e1)" "cinner e1 (U *v e2)" "cinner e2 (U *v e1)" "cinner e2 (U *v e2)"] by blast
  let ?v = "s *s e1 + t *s e2"
  have v0: "?v \<noteq> 0"
  proof
    assume z: "?v = 0"
    have "s = cinner e1 ?v" "t = cinner e2 ?v" by (simp_all only: cinner_plus cinner_scale_right e1 e2 e21 mult_1_right mult_zero_right add_0_left add_0_right)
    thus False using lst(1) unfolding z by simp
  qed
  have nv: "cinner n ?v = 0" by (simp add: cinner_plus cinner_scale_right e1 e2)
  have Uv: "U *v ?v = l *s ?v"
  proof -
    let ?w = "U *v ?v"
    have "cinner e1 ?w = l * s" "cinner e2 ?w = l * t" using lst(2,3) by (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right mult.commute)
    hence "?w = (l * s) *s e1 + (l * t) *s e2" using e2(4)[OF UL[OF nv]] by simp
    thus ?thesis by (simp add: vec.scale_right_distrib vec.scale_scale)
  qed
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R ?v) (r *\<^sub>R ?v) = 1" using unit_multiple[OF v0] by blast
  define x where "x = of_real r *s ?v"
  have x: "cinner x x = 1" "cinner n x = 0" "U *v x = l *s x"
  proof -
    show "cinner x x = 1" using r(2) unfolding x_def by (simp only: vec_scaleR)
    show "cinner n x = 0" unfolding x_def cinner_scale_right nv by simp
    show "U *v x = l *s x" unfolding x_def matrix_vector_linear(5) Uv vec.scale_scale by (simp only: mult.commute)
  qed
  obtain y where y: "cinner y y = 1" "cinner n y = 0" "cinner x y = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> v = cinner x v *s x + cinner y v *s y"
    using plane_basis[OF n(1) x(1,2)] by blast
  have yx: "cinner y x = 0" by (rule cinner_zero_flip[OF y(3)])
  have L: "x \<in> image_of A a" "y \<in> image_of A a" using x(2) y(2) n(3) by simp_all
  have ll: "cnj l * l = 1" using iso[OF L(1) L(1)] by (simp add: x cinner_scale_left cinner_scale_right mult.commute)
  hence l0: "l \<noteq> 0" by auto
  define k where "k = cinner y (U *v y)"
  have "cnj l * cinner x (U *v y) = 0" using iso[OF L] unfolding x(3) cinner_scale_left y(3) .
  hence Uy: "U *v y = k *s y" using y(4)[OF UL[OF y(2)]] l0 by (simp add: k_def)
  have kk: "cnj k * k = 1" using iso[OF L(2) L(2)] by (simp add: Uy y cinner_scale_left cinner_scale_right mult.commute)
  have lk: "l \<noteq> k"
  proof
    assume e: "l = k"
    have on: "U *v v = l *s v" if v: "cinner n v = 0" for v
      by (subst (1 2) y(4)[OF v]) (simp add: matrix_vector_linear x(3) Uy e vec.scale_right_distrib vec.scale_scale mult.commute)
    have ba: "M *v b = l *s (M *v a)" if M: "M \<in> kraus_space A" for M
    proof -
      have "M *v a \<in> image_of A a" using M by (simp add: image_of_def)
      thus ?thesis using on[of "M *v a"] U[OF M] unfolding n(3) by simp
    qed
    have "b = l *s a" by (rule equal_on_kraus_space[OF ch]) (simp only: matrix_vector_linear(5) ba[OF kraus_in_space])
    thus False using ab(3) by blast
  qed
  have xy2: "outer x y \<in> complement A 2"
  proof -
    have "outer x y - outer (U *v x) (U *v y) = mscale (1 - l * cnj k) (outer x y)" unfolding x(3) Uy by (simp add: outer_def vec_eq_iff algebra_simps)
    hence 1: "mscale (1 - l * cnj k) (outer x y) \<in> complement A 2" using F[OF L] by simp
    have 2: "1 - l * cnj k \<noteq> 0"
    proof
      assume "1 - l * cnj k = 0"
      hence "k = l * (cnj k * k)" by simp
      thus False using kk lk by simp
    qed
    have "mscale (1 / (1 - l * cnj k)) (mscale (1 - l * cnj k) (outer x y)) \<in> complement A 2" by (rule mspace.subspace_scale[OF subspace_perp 1])
    thus ?thesis using 2 by (simp add: mspace.scale_scale)
  qed
  hence sxy: "separated A x y" using complement_decreasing[OF ch, of 1 2] separated_iff[of x y A] by auto
  have x0: "x \<noteq> 0" and y0: "y \<noteq> 0" using x(1) y(1) by auto
  have pure: "\<exists>u'. pure_image A u u'" if uw: "separated A u w" "u \<noteq> 0" "w \<noteq> 0" "u \<in> image_of A a" "w \<in> image_of A a" for u w
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain M N where MN: "M \<in> kraus_space A" "N \<in> kraus_space A" "M *v u \<noteq> 0" "\<And>c. N *v u \<noteq> c *s (M *v u)" using line_or_two[OF ch uw(2)] by blast
    obtain Q where Q: "Q \<in> kraus_space A" "Q *v w \<noteq> 0" using no_common_kernel[OF ch, of w] uw(3) by blast
    obtain c d where cd: "Q *v w = c *s (M *v u) + d *s (N *v u)"
      using spanned_by_two[OF n(2) n(4)[OF uw(4) MN(1)] n(4)[OF uw(4) MN(2)] n(4)[OF uw(5) Q(1)] MN(3,4)] by blast
    have "cinner (Q *v w) (M *v u) = 0" "cinner (Q *v w) (N *v u) = 0" using separatedD[OF separated_sym[OF uw(1)] Q(1)] MN by simp_all
    hence "cinner (Q *v w) (c *s (M *v u) + d *s (N *v u)) = 0" by (simp add: cinner_plus cinner_scale_right)
    thus False using Q(2) unfolding cd[symmetric] by (simp add: cinner_self_norm)
  qed
  obtain x' where x': "pure_image A x x'" using pure[OF sxy x0 y0 L] by blast
  obtain y' where y': "pure_image A y y'" using pure[OF separated_sym[OF sxy] y0 x0 L(2,1)] by blast
  define p where "p = b - k *s a"
  define q where "q = b - l *s a"
  have images: "M *v p = ((l - k) * cinner x (M *v a)) *s x" "M *v q = ((k - l) * cinner y (M *v a)) *s y" if M: "M \<in> kraus_space A" for M
  proof -
    let ?c = "cinner x (M *v a)" and ?d = "cinner y (M *v a)"
    have "cinner n (M *v a) = 0" using M n(3) by (auto simp: image_of_def)
    hence e: "M *v a = ?c *s x + ?d *s y" by (rule y(4))
    have "M *v b = U *v (?c *s x + ?d *s y)" using U[OF M] e by simp
    hence f: "M *v b = (?c * l) *s x + (?d * k) *s y" by (simp add: matrix_vector_linear x(3) Uy vec.scale_scale)
    have "M *v p = (?c * l) *s x + (?d * k) *s y - k *s (?c *s x + ?d *s y)" unfolding p_def matrix_vector_linear f using e by simp
    thus "M *v p = ((l - k) * ?c) *s x" by (simp add: vec_eq_iff algebra_simps)
    have "M *v q = (?c * l) *s x + (?d * k) *s y - l *s (?c *s x + ?d *s y)" unfolding q_def matrix_vector_linear f using e by simp
    thus "M *v q = ((k - l) * ?d) *s y" by (simp add: vec_eq_iff algebra_simps)
  qed
  have pq0: "p \<noteq> 0" "q \<noteq> 0" using ab(3)[of k] ab(3)[of l] by (simp_all add: p_def q_def)
  have "pure_image A p x" unfolding pure_image_def using pq0(1) x(1) images(1) by (auto simp: cinner_scale_right)
  moreover have "pure_image A q y" unfolding pure_image_def using pq0(2) y(1) images(2) by (auto simp: cinner_scale_right)
  ultimately show ?thesis using n(1) x(1,2) y xy2 x' y' by blast
qed

definition permuted_lines :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> bool" where
  "permuted_lines A x y x' y' \<longleftrightarrow> cinner x x = 1 \<and> cinner y y = 1 \<and> cinner x y = 0 \<and> pure_image A x x' \<and> pure_image A y y' \<and>
    ((\<exists>c. x' = c *s x) \<and> (\<exists>c. y' = c *s y) \<or> (\<exists>c. x' = c *s y) \<and> (\<exists>c. y' = c *s x))"

lemma same_image_parallel: "pure_image A u v \<Longrightarrow> pure_image A u w \<Longrightarrow> channel A \<Longrightarrow> \<exists>c. v = c *s w" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  using pure_active[of A u v] pure_imageD(3)[of A u v] pure_imageD(3)[of A u w] by (metis vec.scale_one)

lemma permuted_lines_exist:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and ab: "a \<noteq> 0" "b \<noteq> 0" "\<And>c. b \<noteq> c *s a" and D: "outer a a - outer b b \<in> complement A 3"
  shows "\<exists>x y x' y'. permuted_lines A x y x' y' \<and> outer x y \<in> complement A 2"
proof -
  note ch = activeD(1)[OF act] and irr = activeD(2)[OF act]
  obtain n x y x' y' p q where n: "n \<noteq> 0" and xy: "cinner x x = 1" "cinner y y = 1" "cinner x y = 0" "cinner n x = 0" "cinner n y = 0"
    and pl: "\<And>v. cinner n v = 0 \<Longrightarrow> v = cinner x v *s x + cinner y v *s y" and xy2: "outer x y \<in> complement A 2"
    and px: "pure_image A x x'" and py: "pure_image A y y'" and pp: "pure_image A p x" and pq: "pure_image A q y"
    using pure_pair_in_plane[OF act ab D] by metis
  have yx: "cinner y x = 0" by (rule cinner_zero_flip[OF xy(3)])
  have sxy: "separated A x y" using xy2 complement_decreasing[OF ch, of 1 2] separated_iff[of x y A] by auto
  have o': "cinner x' y' = 0" using sxy both_pure_separated[OF ch px py] by simp
  have spq: "separated A p q" using both_pure_separated[OF ch pp pq] xy(3) by simp
  note p0 = pure_imageD(1)[OF pp] and q0 = pure_imageD(1)[OF pq] and x0 = pure_imageD(1)[OF px] and y0 = pure_imageD(1)[OF py]
  have par: "\<exists>c. w = c *s v" if "separated A u v" "separated A u w" "u \<noteq> 0" "v \<noteq> 0" for u v w
    using reducible_from_two[OF ch that(3) that(1,2,4)] irr by blast
  have in_plane: "(\<exists>c. u = c *s x) \<or> (\<exists>c. u = c *s y)" if u: "pure_image A u u'" "cinner n u = 0" for u u'
  proof -
    have "pure_image A (cinner x u *s x + cinner y u *s y) u'" using u(1) pl[OF u(2)] by simp
    hence "cinner x u = 0 \<or> cinner y u = 0" by (rule pure_in_plane[OF act px py o'])
    thus ?thesis using pl[OF u(2)] by (metis add.left_neutral add.right_neutral vec.scale_zero_left)
  qed
  have cz: "c \<noteq> 0" if "u = c *s w" "u \<noteq> 0" for u w :: "complex ^ 3" and c using that by auto
  have sepL: "separated A (c *s u) v \<Longrightarrow> c \<noteq> 0 \<Longrightarrow> separated A u v" for c u v using separated_scale[of c 1 A u v] by simp
  have main: "(\<exists>c. p = c *s x) \<and> (\<exists>c. q = c *s y) \<or> (\<exists>c. p = c *s y) \<and> (\<exists>c. q = c *s x)"
  proof -
    consider "cinner n p = 0" | "cinner n q = 0" | "cinner n p \<noteq> 0" "cinner n q \<noteq> 0" by blast
    thus ?thesis
    proof cases
      case 1
      from in_plane[OF pp 1] show ?thesis
      proof (elim disjE exE)
        fix c assume c: "p = c *s x"
        have "separated A x q" using spq cz[OF c p0] unfolding c by (rule sepL)
        thus ?thesis using par[OF sxy _ x0 y0] c by blast
      next
        fix c assume c: "p = c *s y"
        have "separated A y q" using spq cz[OF c p0] unfolding c by (rule sepL)
        thus ?thesis using par[OF separated_sym[OF sxy] _ y0 x0] c by blast
      qed
    next
      case 2
      from in_plane[OF pq 2] show ?thesis
      proof (elim disjE exE)
        fix c assume c: "q = c *s x"
        have "separated A x p" using separated_sym[OF spq] cz[OF c q0] unfolding c by (rule sepL)
        thus ?thesis using par[OF sxy _ x0 y0] c by blast
      next
        fix c assume c: "q = c *s y"
        have "separated A y p" using separated_sym[OF spq] cz[OF c q0] unfolding c by (rule sepL)
        thus ?thesis using par[OF separated_sym[OF sxy] _ y0 x0] c by blast
      qed
    next
      case 3
      define \<alpha> where "\<alpha> = cinner n q"
      define \<beta> where "\<beta> = - cinner n p"
      have ab0: "\<alpha> \<noteq> 0" "\<beta> \<noteq> 0" using 3 by (simp_all add: \<alpha>_def \<beta>_def)
      let ?v = "\<alpha> *s p + \<beta> *s q"
      have nv: "cinner n ?v = 0" by (simp add: cinner_plus cinner_diff cinner_scale_right \<alpha>_def \<beta>_def)
      define \<gamma> where "\<gamma> = cinner x ?v"
      define \<delta> where "\<delta> = cinner y ?v"
      have v: "?v = \<gamma> *s x + \<delta> *s y" unfolding \<gamma>_def \<delta>_def by (rule pl[OF nv])
      have v0: "?v \<noteq> 0"
      proof
        assume "?v = 0"
        hence "cinner q ?v = 0" by simp
        hence "\<beta> * cinner q q = 0" using separated_orthogonal[OF ch separated_sym[OF spq]] by (simp add: cinner_plus cinner_scale_right)
        thus False using ab0 q0 by (simp add: cinner_self_norm)
      qed
      have notpure: "\<not> pure_image A ?v w" for w using pure_in_plane[OF act pp pq xy(3), of \<alpha> \<beta> w] ab0 by blast
      have gd: "\<gamma> \<noteq> 0" "\<delta> \<noteq> 0"
      proof -
        show "\<gamma> \<noteq> 0"
        proof
          assume z: "\<gamma> = 0"
          hence "?v = \<delta> *s y" using v by simp
          thus False using notpure pure_scale[OF py, of \<delta>] v0 by (metis vec.scale_zero_left)
        qed
        show "\<delta> \<noteq> 0"
        proof
          assume z: "\<delta> = 0"
          hence "?v = \<gamma> *s x" using v by simp
          thus False using notpure pure_scale[OF px, of \<gamma>] v0 by (metis vec.scale_zero_left)
        qed
      qed
      have split: "(\<alpha> * cinner x (M *v p)) *s x + (\<beta> * cinner y (M *v q)) *s y = \<gamma> *s (M *v x) + \<delta> *s (M *v y)" if M: "M \<in> kraus_space A" for M
      proof -
        have "M *v ?v = \<alpha> *s (M *v p) + \<beta> *s (M *v q)" by (simp add: matrix_vector_linear)
        also have "\<dots> = (\<alpha> * cinner x (M *v p)) *s x + (\<beta> * cinner y (M *v q)) *s y"
          by (subst pure_imageD(3)[OF pp M], subst pure_imageD(3)[OF pq M]) (simp add: vec.scale_scale)
        finally show ?thesis unfolding v by (simp add: matrix_vector_linear)
      qed
      have nyx: "y \<noteq> c *s x" "x \<noteq> c *s y" for c using orthogonal_nonparallel[OF xy(3) y0] orthogonal_nonparallel[OF yx x0] by blast+
      obtain M1 where M1: "M1 \<in> kraus_space A" "M1 *v x = x'" "M1 *v y = 0" using pure_independent[OF act px py nyx(1)] by blast
      obtain M2 where M2: "M2 \<in> kraus_space A" "M2 *v y = y'" "M2 *v x = 0" using pure_independent[OF act py px nyx(2)] by blast
      have "cinner n (\<gamma> *s x') = 0" using arg_cong[OF split[OF M1(1)], of "cinner n"] by (simp add: M1(2,3) cinner_plus cinner_scale_right xy)
      hence nx: "cinner n x' = 0" using gd(1) by (simp add: cinner_scale_right)
      have "cinner n (\<delta> *s y') = 0" using arg_cong[OF split[OF M2(1)], of "cinner n"] by (simp add: M2(2,3) cinner_plus cinner_scale_right xy)
      hence ny: "cinner n y' = 0" using gd(2) by (simp add: cinner_scale_right)
      have x'0: "x' \<noteq> 0" and y'0: "y' \<noteq> 0" using pure_imageD(2)[OF px] pure_imageD(2)[OF py] by auto
      have "outer x' y' \<in> complement A 1" using kraus_space_image[of "outer x y" A 1, OF _ M1(1) M2(1)] xy2 by (simp add: sandwich_outer M1 M2 numeral_2_eq_2)
      hence s': "separated A x' y'" by (simp only: separated_iff)
      have perm: "(\<exists>c. x' = c *s x) \<and> (\<exists>c. y' = c *s y) \<or> (\<exists>c. x' = c *s y) \<and> (\<exists>c. y' = c *s x)"
      proof -
        have step: "(\<exists>c. u = c *s x) \<and> (\<exists>c. w = c *s y) \<or> (\<exists>c. u = c *s y) \<and> (\<exists>c. w = c *s x)"
          if u: "pure_image A u u'" "cinner n u = 0" and w: "cinner n w = 0" "cinner u w = 0" for u u' w
        proof -
          have u0: "u \<noteq> 0" by (rule pure_imageD(1)[OF u(1)])
          from in_plane[OF u] show ?thesis
          proof (elim disjE exE)
            fix c assume c: "u = c *s x"
            have "cinner x w = 0" using w(2) cz[OF c u0] unfolding c cinner_scale_left by simp
            thus ?thesis using pl[OF w(1)] c by (metis add_0 vec.scale_zero_left)
          next
            fix c assume c: "u = c *s y"
            have "cinner y w = 0" using w(2) cz[OF c u0] unfolding c cinner_scale_left by simp
            thus ?thesis using pl[OF w(1)] c by (metis add.right_neutral vec.scale_zero_left)
          qed
        qed
        from separated_one_pure[OF ch s' x'0 y'0] show ?thesis
        proof (elim disjE exE)
          fix u' assume "pure_image A x' u'" from step[OF this nx ny o'] show ?thesis .
        next
          fix u' assume "pure_image A y' u'" from step[OF this ny nx cinner_zero_flip[OF o']] show ?thesis by blast
        qed
      qed
      have pn: "p \<noteq> c *s x" "p \<noteq> c *s y" "q \<noteq> c *s x" for c using 3 xy(4,5) by (auto simp: cinner_scale_right)
      have coeff: "\<alpha> * cinner x (M *v p) = cinner x (\<gamma> *s (M *v x) + \<delta> *s (M *v y))" if M: "M \<in> kraus_space A" for M
        unfolding split[OF M, symmetric] by (simp add: cinner_plus cinner_scale_right xy)
      have False using perm
      proof (elim disjE conjE exE)
        fix c d assume c: "x' = c *s x" "y' = d *s y"
        obtain M where M: "M \<in> kraus_space A" "M *v p = x" "M *v x = 0" using pure_independent[OF act pp px nonparallel_sym[OF pn(1) x0]] by blast
        have "M *v y = (cinner y' (M *v y) * d) *s y" using pure_imageD(3)[OF py M(1)] c(2) by (metis vec.scale_scale)
        hence "cinner x (M *v y) = 0" using xy(3) by (metis cinner_scale_right mult_zero_right)
        thus False using coeff[OF M(1)] ab0(1) by (simp add: M xy cinner_plus cinner_scale_right)
      next
        fix c d assume c: "x' = c *s y" "y' = d *s x"
        obtain M where M: "M \<in> kraus_space A" "M *v p = x" "M *v y = 0" using pure_independent[OF act pp py nonparallel_sym[OF pn(2) y0]] by blast
        have "M *v x = (cinner x' (M *v x) * c) *s y" using pure_imageD(3)[OF px M(1)] c(1) by (metis vec.scale_scale)
        hence "cinner x (M *v x) = 0" using xy(3) by (metis cinner_scale_right mult_zero_right)
        thus False using coeff[OF M(1)] ab0(1) by (simp add: M xy cinner_plus cinner_scale_right)
      qed
      thus ?thesis ..
    qed
  qed
  have img: "\<exists>c. u' = c *s w" if u: "pure_image A u u'" and v: "pure_image A v w" "v = c *s u" for u u' v w c
  proof -
    have "pure_image A v u'" unfolding v(2) using pure_scale[OF u cz[OF v(2) pure_imageD(1)[OF v(1)]]] .
    thus ?thesis by (rule same_image_parallel[OF _ v(1) ch])
  qed
  have "(\<exists>c. x' = c *s x) \<and> (\<exists>c. y' = c *s y) \<or> (\<exists>c. x' = c *s y) \<and> (\<exists>c. y' = c *s x)"
    using main img[OF px pp] img[OF py pq] img[OF py pp] img[OF px pq] by blast
  thus ?thesis using xy(1-3) px py xy2 unfolding permuted_lines_def by blast
qed

end

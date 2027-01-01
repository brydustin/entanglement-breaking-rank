theory Irreducible_Systems
  imports Permuted_Lines
begin

section \<open>Irreducible systems on $M_3$\<close>

text \<open>If $S_1$ is irreducible, $S_1\neq S_2\neq M_3$, and $\dim N_3\ge 2$, then $N_2$ is spanned by $xy^*$ and $yx^*$ for two orthogonal lines
that the channel permutes, and hence $N_3=N_2$.\<close>

lemma matrix_coordinates:
  fixes W :: "complex ^ 'd::finite ^ 'd"
  assumes e: "\<And>v. v = cinner x v *s x + cinner y v *s y + cinner z v *s z"
  shows "W = mscale (cinner x (W *v x)) (outer x x) + mscale (cinner y (W *v x)) (outer y x) + mscale (cinner z (W *v x)) (outer z x)
    + mscale (cinner x (W *v y)) (outer x y) + mscale (cinner y (W *v y)) (outer y y) + mscale (cinner z (W *v y)) (outer z y)
    + mscale (cinner x (W *v z)) (outer x z) + mscale (cinner y (W *v z)) (outer y z) + mscale (cinner z (W *v z)) (outer z z)" (is "W = ?R")
proof (rule matrix_eq[THEN iffD2], rule allI)
  fix w
  have W: "W *v u = cinner x (W *v u) *s x + cinner y (W *v u) *s y + cinner z (W *v u) *s z" for u by (rule e)
  have "W *v w = cinner x w *s (W *v x) + cinner y w *s (W *v y) + cinner z w *s (W *v z)"
    by (subst e[of w]) (simp only: matrix_vector_linear)
  also have "\<dots> = ?R *v w"
    by (subst W[of x], subst W[of y], subst W[of z]) (simp add: matrix_vector_linear cinner_outer vec_eq_iff algebra_simps)
  finally show "W *v w = ?R *v w" .
qed

lemma trace_scaled: "trace (mscale c M) = c * trace M" for M :: "complex ^ 'd::finite ^ 'd"
  by (simp add: trace_def sum_distrib_left)

lemma trace_coordinates:
  fixes W P Q :: "complex ^ 'd::finite ^ 'd"
  assumes e: "\<And>v. v = cinner x v *s x + cinner y v *s y + cinner z v *s z"
  shows "trace (P ** W ** adj Q) = cinner x (W *v x) * cinner (Q *v x) (P *v x) + cinner y (W *v x) * cinner (Q *v x) (P *v y) + cinner z (W *v x) * cinner (Q *v x) (P *v z)
    + cinner x (W *v y) * cinner (Q *v y) (P *v x) + cinner y (W *v y) * cinner (Q *v y) (P *v y) + cinner z (W *v y) * cinner (Q *v y) (P *v z)
    + cinner x (W *v z) * cinner (Q *v z) (P *v x) + cinner y (W *v z) * cinner (Q *v z) (P *v y) + cinner z (W *v z) * cinner (Q *v z) (P *v z)"
  by (subst matrix_coordinates[OF e, of W])
    (simp only: mult_add mult_mscale sandwich_outer trace_add trace_scaled trace_outer)

lemma second_complement_trace:
  assumes W: "W \<in> complement A 2" and M: "M \<in> kraus_space A" "M' \<in> kraus_space A" "N \<in> kraus_space A" "N' \<in> kraus_space A"
  shows "trace ((M ** M') ** W ** adj (N ** N')) = 0"
proof -
  have "M' ** W ** adj N' \<in> complement A 1" using kraus_space_image[of W A 1, OF _ M(2,4)] W by (simp add: numeral_2_eq_2)
  hence "trace (M ** (M' ** W ** adj N') ** adj N) = 0" using M(1,3) unfolding first_complement by blast
  thus ?thesis by (simp add: adj_mult matrix_mul_assoc)
qed

lemma active_direction:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and p: "pure_image A x x'" and y: "\<And>M. M \<in> kraus_space A \<Longrightarrow> cinner x' (M *v y) = 0"
    and z: "cinner x z = 0" and e: "\<And>v. cinner x v = 0 \<Longrightarrow> \<exists>a b. v = a *s y + b *s z"
  shows "\<exists>E\<in>kraus_space A. E *v x = 0 \<and> cinner x' (E *v z) \<noteq> 0"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  note ch = activeD(1)[OF act]
  have "cinner x' (M *v z) = 0" if M: "M \<in> kraus_space A" for M
  proof (rule image_space_choice[where l = "\<lambda>M. cinner x' (M *v x)" and f = "\<lambda>M. cinner x' (M *v z)", OF _ _ _ _ _ _ M])
    have "cnj (cinner x' (A i *v x)) * cinner x' (A i *v z) = cinner (A i *v x) (A i *v z)" for i
      by (subst (2) pure_imageD(3)[OF p kraus_in_space]) (simp add: cinner_scale_left)
    thus "(\<Sum>i\<in>UNIV. cnj (cinner x' (A i *v x)) * cinner x' (A i *v z)) = 0" using channel_columns[OF ch, of x z] z by simp
    show "cinner x' (M *v z) = 0" if "M \<in> kraus_space A" "cinner x' (M *v x) = 0" for M
      using n that pure_imageD(3)[OF p that(1)] by auto
  qed (simp_all add: image_functional)
  hence "separated A x v" if v: "cinner x v = 0" for v
    using e[OF v] y unfolding separated_images[OF ch p] by (auto simp: matrix_vector_linear cinner_plus cinner_scale_right)
  hence "reducible A" unfolding reducible_def using pure_imageD(1)[OF p] by blast
  thus False using activeD(2)[OF act] by blast
qed

lemma unit_multiple_phase: "cinner x x = 1 \<Longrightarrow> x' = c *s x \<Longrightarrow> cinner x' x' = 1 \<Longrightarrow> c \<noteq> 0" for x x' :: "complex ^ 'd::finite"
  by auto

lemma permuted_lines_vanish:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and l: "permuted_lines A x y x' y'" and W: "W \<in> complement A 2" "adj W = W" "cinner x (W *v y) = 0"
  shows "W = 0"
proof -
  note ch = activeD(1)[OF act] and irr = activeD(2)[OF act]
  have xy: "cinner x x = 1" "cinner y y = 1" "cinner x y = 0" and px: "pure_image A x x'" and py: "pure_image A y y'"
    and perm: "(\<exists>c. x' = c *s x) \<and> (\<exists>c. y' = c *s y) \<or> (\<exists>c. x' = c *s y) \<and> (\<exists>c. y' = c *s x)"
    using l unfolding permuted_lines_def by blast+
  have yx: "cinner y x = 0" by (rule cinner_zero_flip[OF xy(3)])
  obtain z where z: "cinner z z = 1" "cinner x z = 0" "cinner y z = 0" and e: "\<And>v. v = cinner x v *s x + cinner y v *s y + cinner z v *s z"
    using third_vector[OF xy] by blast
  have x0: "x \<noteq> 0" and y0: "y \<noteq> 0" using xy by auto
  have u: "cinner x' x' = 1" "cinner y' y' = 1" using pure_imageD(2)[OF px] pure_imageD(2)[OF py] by auto
  have o: "cinner x' y' = 0" "cinner y' x' = 0" using perm xy(3) yx by (auto simp: cinner_scale_left cinner_scale_right)
  define s t r \<alpha> \<beta> where "s = cinner x (W *v x)" and "t = cinner y (W *v y)" and "r = cinner z (W *v z)" and "\<alpha> = cinner x (W *v z)" and "\<beta> = cinner y (W *v z)"
  have herm: "cinner u (W *v v) = cnj (cinner v (W *v u))" for u v using cinner_hermitian[OF W(2), of u v] cinner_commute[of "W *v u" v] by simp
  have w: "cinner z (W *v x) = cnj \<alpha>" "cinner z (W *v y) = cnj \<beta>" "cinner y (W *v x) = 0"
    unfolding \<alpha>_def \<beta>_def by (rule herm, rule herm, subst herm, simp add: W(3))
  define T where "T px py pz qx qy qz = s * cinner qx px + cnj \<alpha> * cinner qx pz + t * cinner qy py + cnj \<beta> * cinner qy pz + \<alpha> * cinner qz px + \<beta> * cinner qz py + r * cinner qz pz"
    for px py pz qx qy qz :: "complex ^ 3"
  have T: "trace (P ** W ** adj Q) = T (P *v x) (P *v y) (P *v z) (Q *v x) (Q *v y) (Q *v z)" for P Q
    unfolding trace_coordinates[OF e, of P W Q] T_def w W(3) s_def[symmetric] t_def[symmetric] r_def[symmetric] \<alpha>_def[symmetric] \<beta>_def[symmetric] by simp
  have k0: "s + t + r = 0"
  proof -
    have "trace (mat 1 ** W ** adj (mat 1)) = 0" using complement_traceless[OF ch W(1)] by simp
    thus ?thesis unfolding T by (simp add: T_def xy yx z cinner_zero_flip[OF z(2)] cinner_zero_flip[OF z(3)])
  qed
  have k1: "T (M *v x) (M *v y) (M *v z) (N *v x) (N *v y) (N *v z) = 0" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
  proof -
    have "W \<in> complement A 1" by (rule subsetD[OF complement_decreasing[OF ch] W(1)]) simp
    thus ?thesis using that unfolding T[symmetric] first_complement by blast
  qed
  have k2: "T (M *v (M' *v x)) (M *v (M' *v y)) (M *v (M' *v z)) (N *v (N' *v x)) (N *v (N' *v y)) (N *v (N' *v z)) = 0"
    if "M \<in> kraus_space A" "M' \<in> kraus_space A" "N \<in> kraus_space A" "N' \<in> kraus_space A" for M M' N N'
    using second_complement_trace[OF W(1) that] unfolding T by (simp add: matrix_vector_mul_assoc)
  have nyx: "y \<noteq> c *s x" "x \<noteq> c *s y" for c using orthogonal_nonparallel[OF xy(3) y0] orthogonal_nonparallel[OF yx x0] by blast+
  obtain A0 where A0: "A0 \<in> kraus_space A" "A0 *v x = x'" "A0 *v y = 0" using pure_independent[OF act px py nyx(1)] by blast
  obtain B0 where B0: "B0 \<in> kraus_space A" "B0 *v y = y'" "B0 *v x = 0" using pure_independent[OF act py px nyx(2)] by blast
  define p p' where "p = A0 *v z" and "p' = B0 *v z"
  have a0: "A0 *v z = p" and b0: "B0 *v z = p'" by (simp_all add: p_def p'_def)
  have "cinner x' (M *v y) = 0" "cinner y' (M *v x) = 0" if "M \<in> kraus_space A" for M
    by (subst pure_imageD(3)[OF py that], simp add: cinner_scale_right o) (subst pure_imageD(3)[OF px that], simp add: cinner_scale_right o)
  note off = this
  have ex: "\<exists>a b. v = a *s y + b *s z" if "cinner x v = 0" for v using e[of v] that by (intro exI[of _ "cinner y v"] exI[of _ "cinner z v"]) simp
  have ey: "\<exists>a b. v = a *s x + b *s z" if "cinner y v = 0" for v using e[of v] that by (intro exI[of _ "cinner x v"] exI[of _ "cinner z v"]) simp
  obtain E where E: "E \<in> kraus_space A" "E *v x = 0" "cinner x' (E *v z) \<noteq> 0" using active_direction[OF act px off(1) z(2) ex] by blast
  obtain F where F: "F \<in> kraus_space A" "F *v y = 0" "cinner y' (F *v z) \<noteq> 0" using active_direction[OF act py off(2) z(3) ey] by blast
  have "r = 0 \<and> (\<alpha> = 0 \<or> \<beta> = 0)"
  proof (cases "\<exists>D\<in>kraus_space A. D *v x = 0 \<and> D *v y = 0 \<and> D *v z \<noteq> 0")
    case True
    then obtain D where D: "D \<in> kraus_space A" "D *v x = 0" "D *v y = 0" "D *v z \<noteq> 0" by blast
    have r: "r = 0" using k1[OF D(1) D(1)] D(4) by (simp add: T_def D(2,3) cinner_self_zero)
    have "\<alpha> = 0 \<or> \<beta> = 0"
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      have "separated A x' (D *v z)" unfolding separated_def using k2[OF _ D(1) _ A0(1)] n by (simp add: T_def D(2,3) A0(2,3) r)
      moreover have "separated A y' (D *v z)" unfolding separated_def using k2[OF _ D(1) _ B0(1)] n by (simp add: T_def D(2,3) B0(2,3) r)
      moreover have "x' \<noteq> 0" "y' \<noteq> 0" using u by auto
      moreover have "y' \<noteq> c *s x'" for c by (rule orthogonal_nonparallel[OF o(1)]) fact
      ultimately have "reducible A" using reducible_from_two[OF ch D(4) separated_sym separated_sym, of x' y'] by blast
      thus False using irr by blast
    qed
    thus ?thesis using r by simp
  next
    case False
    have two: "M = mscale (cinner x' (M *v x)) A0 + mscale (cinner y' (M *v y)) B0" if M: "M \<in> kraus_space A" for M
    proof -
      let ?R = "mscale (cinner x' (M *v x)) A0 + mscale (cinner y' (M *v y)) B0"
      let ?N = "M - ?R"
      have N: "?N \<in> kraus_space A" by (intro kraus_space_diff kraus_space_add kraus_space_scale M A0(1) B0(1))
      have 1: "?N *v x = 0" unfolding matrix_vector_linear A0 B0 using pure_imageD(3)[OF px M] by simp
      have 2: "?N *v y = 0" unfolding matrix_vector_linear A0 B0 using pure_imageD(3)[OF py M] by simp
      have 3: "?N *v z = 0" using False N 1 2 by blast
      have "?N *v v = 0" for v by (subst e[of v]) (simp only: matrix_vector_linear(4,5) 1 2 3 vec.scale_zero_right add_0_left)
      hence "?N = 0" by (simp add: matrix_eq)
      thus ?thesis by simp
    qed
    have xp: "cinner x' p' \<noteq> 0"
    proof
      assume h: "cinner x' p' = 0"
      have "cinner x' (E *v z) = 0" by (subst two[OF E(1)]) (simp add: matrix_vector_linear E(2) b0 cinner_plus cinner_scale_right h)
      thus False using E(3) by simp
    qed
    have yp: "cinner y' p \<noteq> 0"
    proof
      assume h: "cinner y' p = 0"
      have "cinner y' (F *v z) = 0" by (subst two[OF F(1)]) (simp add: matrix_vector_linear F(2) a0 cinner_plus cinner_scale_right h)
      thus False using F(3) by simp
    qed
    have px': "cinner p' x' \<noteq> 0" "cinner p y' \<noteq> 0" using xp yp cinner_zero_flip by blast+
    have Ap: "A0 *v p = cinner x p *s x' + cinner z p *s p" by (subst e[of p]) (simp add: matrix_vector_linear A0(2,3) a0)
    have Bp: "B0 *v p = cinner y p *s y' + cinner z p *s p'" by (subst e[of p]) (simp add: matrix_vector_linear B0(2,3) b0)
    from perm show ?thesis
    proof (elim disjE conjE exE)
      fix c d assume c: "x' = c *s x" "y' = d *s y"
      have c0: "c \<noteq> 0" "d \<noteq> 0" using u c by auto
      have im: "A0 *v x' = c *s x'" "A0 *v y' = 0" "B0 *v x' = 0" "B0 *v y' = d *s y'"
        by (subst c, simp add: matrix_vector_linear A0 B0)+
      have yp': "cinner y p \<noteq> 0" using yp unfolding c(2) cinner_scale_left by simp
      have z1: "cinner z p = 0" if "B0 *v p = 0 \<or> cinner (B0 *v p) x' = 0"
      proof -
        have "cinner x' (B0 *v p) = 0" using that cinner_zero_flip by auto
        thus ?thesis using xp unfolding Bp by (simp add: cinner_plus cinner_scale_right o)
      qed
      have "r * cinner (B0 *v p) (B0 *v p) = 0" using k2[OF B0(1) A0(1) B0(1) A0(1)] by (simp add: T_def A0(2,3) a0 im)
      moreover have "B0 *v p \<noteq> 0" using z1 yp' pure_imageD(2)[OF py] unfolding Bp by auto
      ultimately have r: "r = 0" by (simp add: cinner_self_zero)
      have "\<beta> = 0" if a: "\<alpha> \<noteq> 0"
      proof -
        have "\<alpha> * cinner (B0 *v p) (c *s x') = 0" using k2[OF A0(1) A0(1) B0(1) A0(1)] by (simp add: T_def A0(2,3) a0 im r)
        hence z: "cinner z p = 0" using z1 a c0 by (simp add: cinner_scale_right)
        have "cnj \<beta> * cinner (d *s y') (B0 *v p) = 0" using k2[OF B0(1) A0(1) B0(1) B0(1)] by (simp add: T_def A0(2,3) B0(2,3) a0 im r)
        thus ?thesis using c0 yp' u unfolding Bp z by (simp add: cinner_scale_left cinner_scale_right)
      qed
      thus ?thesis using r by blast
    next
      fix c d assume c: "x' = c *s y" "y' = d *s x"
      have c0: "c \<noteq> 0" "d \<noteq> 0" using u c by auto
      have im: "A0 *v x' = 0" "A0 *v y' = d *s x'" "B0 *v x' = c *s y'" "B0 *v y' = 0"
        by (subst c, simp add: matrix_vector_linear A0 B0)+
      have xp': "cinner x p \<noteq> 0" using yp unfolding c(2) cinner_scale_left by simp
      have z1: "cinner z p = 0" if "A0 *v p = 0 \<or> cinner (A0 *v p) y' = 0"
      proof -
        have "cinner y' (A0 *v p) = 0" using that cinner_zero_flip by auto
        thus ?thesis using yp unfolding Ap by (simp add: cinner_plus cinner_scale_right o)
      qed
      have "r * cinner (A0 *v p) (A0 *v p) = 0" using k2[OF A0(1) A0(1) A0(1) A0(1)] by (simp add: T_def A0(2,3) a0 im)
      moreover have "A0 *v p \<noteq> 0" using z1 xp' pure_imageD(2)[OF px] unfolding Ap by auto
      ultimately have r: "r = 0" by (simp add: cinner_self_zero)
      have "\<beta> = 0" if a: "\<alpha> \<noteq> 0"
      proof -
        have "\<alpha> * cinner (A0 *v p) (c *s y') = 0" using k2[OF B0(1) A0(1) A0(1) A0(1)] by (simp add: T_def A0(2,3) a0 im r)
        hence z: "cinner z p = 0" using z1 a c0 by (simp add: cinner_scale_right)
        have "cnj \<beta> * cinner (d *s x') (A0 *v p) = 0" using k2[OF A0(1) A0(1) A0(1) B0(1)] by (simp add: T_def A0(2,3) B0(2,3) a0 im r)
        thus ?thesis using c0 xp' u unfolding Ap z by (simp add: cinner_scale_left cinner_scale_right)
      qed
      thus ?thesis using r by blast
    qed
  qed
  hence r: "r = 0" and or: "\<alpha> = 0 \<or> \<beta> = 0" by simp_all
  have one: "\<beta> = 0 \<Longrightarrow> \<alpha> = 0" using k1[OF A0(1) E(1)] E(3) cinner_zero_flip[of "E *v z" x'] by (auto simp: T_def A0(2,3) E(2) r)
  have two: "\<alpha> = 0 \<Longrightarrow> \<beta> = 0" using k1[OF B0(1) F(1)] F(3) cinner_zero_flip[of "F *v z" y'] by (auto simp: T_def B0(2,3) F(2) r)
  have ab: "\<alpha> = 0" "\<beta> = 0" using or one two by blast+
  have s: "s = 0" using k1[OF A0(1) A0(1)] by (simp add: T_def A0(2,3) ab r u)
  have t: "t = 0" using k0 s r by simp
  show "W = 0"
    by (subst matrix_coordinates[OF e, of W]) (simp add: w W(3) ab s t r s_def[symmetric] t_def[symmetric] r_def[symmetric] \<alpha>_def[symmetric] \<beta>_def[symmetric])
qed

theorem irreducible_systems:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 3 = complement A 2"
proof
  note ch = activeD(1)[OF act]
  show "complement A 3 \<subseteq> complement A 2" by (rule complement_decreasing[OF ch]) simp
  obtain W where W: "W \<in> complement A 3" "W \<noteq> 0" "adj W = W" "\<exists>v. v \<noteq> 0 \<and> W *v v = 0"
    using singular_hermitian_exists[OF subspace_perp perp_power_system_adj d] by blast
  then obtain v where v: "v \<noteq> 0" "W *v v = 0" by blast
  obtain a b r where r: "r \<noteq> 0" and ab: "cinner a a = 1" "cinner b b = 1" "cinner a b = 0" and Wab: "W = mscale r (outer a a - outer b b)"
    using difference_of_projections[OF W(2,3) complement_traceless[OF ch W(1)] v] by blast
  have "mscale (1 / r) W \<in> complement A 3" by (rule mspace.subspace_scale[OF subspace_perp W(1)])
  hence D: "outer a a - outer b b \<in> complement A 3" using r unfolding Wab by (simp add: mspace.scale_scale)
  have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using ab by auto
  obtain x y x' y' where l: "permuted_lines A x y x' y'" and xy2: "outer x y \<in> complement A 2"
    using permuted_lines_exist[OF act a0 b0 orthogonal_nonparallel[OF ab(3) b0] D] by blast
  have xy: "cinner x x = 1" "cinner y y = 1" "cinner x y = 0" and px: "pure_image A x x'" and py: "pure_image A y y'"
    and perm: "(\<exists>c. x' = c *s x) \<and> (\<exists>c. y' = c *s y) \<or> (\<exists>c. x' = c *s y) \<and> (\<exists>c. y' = c *s x)"
    using l unfolding permuted_lines_def by blast+
  have yx: "cinner y x = 0" by (rule cinner_zero_flip[OF xy(3)])
  have yx2: "outer y x \<in> complement A 2" using perp_power_system_adj[OF xy2] by (simp add: adj_outer)
  let ?T = "mspace.span {outer x y, outer y x}"
  have T: "mspace.subspace ?T" by (rule mspace.subspace_span)
  have "complement A 2 \<subseteq> ?T"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    from hermitian_element[OF subspace_perp perp_power_system_adj T this] obtain H where H: "H \<in> complement A 2" "adj H = H" "H \<notin> ?T" by blast
    let ?k = "cinner x (H *v y)"
    let ?S = "mscale ?k (outer x y) + mscale (cnj ?k) (outer y x)"
    have S: "?S \<in> ?T" by (intro mspace.span_add mspace.span_scale mspace.span_base) simp_all
    have 1: "H - ?S \<in> complement A 2"
      by (rule mspace.subspace_diff[OF subspace_perp H(1)], rule mspace.subspace_add[OF subspace_perp])
        (rule mspace.subspace_scale[OF subspace_perp xy2], rule mspace.subspace_scale[OF subspace_perp yx2])
    have 2: "adj (H - ?S) = H - ?S"
    proof -
      have "adj (H - ?S) = adj H - adj ?S" by (simp add: adj_def vec_eq_iff)
      also have "adj ?S = mscale (cnj ?k) (outer y x) + mscale ?k (outer x y)" by (simp add: adj_def outer_def vec_eq_iff)
      finally show ?thesis unfolding H(2) by (simp add: add.commute)
    qed
    have 3: "cinner x ((H - ?S) *v y) = 0" by (simp add: matrix_vector_linear cinner_outer cinner_diff cinner_plus cinner_scale_right xy)
    have "H - ?S = 0" by (rule permuted_lines_vanish[OF act l 1 2 3])
    thus False using H(3) S by simp
  qed
  moreover have "outer x y \<in> complement A 3" "outer y x \<in> complement A 3"
  proof -
    have "outer x' y' \<in> complement A 2"
      using perm by (elim disjE conjE exE) (simp_all only: outer_scales mspace.subspace_scale[OF subspace_perp] xy2 yx2)
    hence "mscale (cinner x' (A i *v x) * cnj (cinner y' (A j *v y))) (outer x' y') \<in> complement A 2" for i j
      by (rule mspace.subspace_scale[OF subspace_perp])
    moreover have "A i ** outer x y ** adj (A j) = mscale (cinner x' (A i *v x) * cnj (cinner y' (A j *v y))) (outer x' y')" for i j
      unfolding sandwich_outer by (subst pure_imageD(3)[OF px kraus_in_space], subst pure_imageD(3)[OF py kraus_in_space]) (simp only: outer_scales mspace.scale_scale mult.commute)
    ultimately have "outer x y \<in> complement A (Suc 2)" unfolding perp_power_system_Suc by simp
    thus "outer x y \<in> complement A 3" by simp
    from perp_power_system_adj[OF this] show "outer y x \<in> complement A 3" by (simp add: adj_outer)
  qed
  hence "?T \<subseteq> complement A 3" by (intro mspace.span_minimal subspace_perp) simp
  ultimately show "complement A 2 \<subseteq> complement A 3" by blast
qed

end

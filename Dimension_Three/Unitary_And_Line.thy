theory Unitary_And_Line
  imports Diagonal_Systems
begin

section \<open>Kraus spaces spanned by a unitary and a line\<close>

text \<open>Here $\mathcal K$ is spanned by a unitary $V$ and $Vxx^*$. This is the case $\dim S_1=2$.\<close>

definition unitary_and_line :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> complex ^ 3 ^ 3 \<Rightarrow> complex ^ 3 \<Rightarrow> bool" where
  "unitary_and_line A V x \<longleftrightarrow> channel A \<and> cinner x x = 1 \<and> adj V ** V = mat 1 \<and> V ** adj V = mat 1 \<and> V \<in> kraus_space A \<and> outer (V *v x) x \<in> kraus_space A \<and>
    (\<forall>i. \<exists>a b. A i = mscale a V + mscale b (outer (V *v x) x))"

lemma unitary_and_lineD:
  assumes "unitary_and_line A V x"
  shows "channel A" "cinner x x = 1" "adj V ** V = mat 1" "V ** adj V = mat 1" "V \<in> kraus_space A" "outer (V *v x) x \<in> kraus_space A"
    "\<And>i. \<exists>a b. A i = mscale a V + mscale b (outer (V *v x) x)"
  using assms unfolding unitary_and_line_def by blast+

lemma unitary_and_line_step:
  assumes K: "unitary_and_line A V x"
  shows "W \<in> complement A (Suc k) \<longleftrightarrow> V ** W ** adj V \<in> complement A k \<and> outer (V *v (W *v x)) (V *v x) \<in> complement A k \<and>
    outer (V *v x) (V *v (adj W *v x)) \<in> complement A k \<and> mscale (cinner x (W *v x)) (outer (V *v x) (V *v x)) \<in> complement A k"
proof -
  let ?L = "outer (V *v x) x"
  have aL: "adj ?L = outer x (V *v x)" by (rule adj_outer)
  have r: "V ** W ** adj ?L = outer (V *v (W *v x)) (V *v x)" unfolding aL by (simp add: matrix_outer matrix_mul_assoc matrix_vector_mul_assoc)
  have l: "?L ** W ** adj V = outer (V *v x) (V *v (adj W *v x))"
  proof -
    have "?L ** W = adj (adj W ** adj ?L)" by (simp add: adj_mult)
    also have "\<dots> = outer (V *v x) (adj W *v x)" unfolding aL matrix_outer adj_outer ..
    finally show ?thesis by (simp add: outer_adj)
  qed
  have b: "?L ** W ** adj ?L = mscale (cinner x (W *v x)) (outer (V *v x) (V *v x))"
    unfolding aL matrix_outer by (simp only: matrix_vector_mul_assoc[symmetric] cinner_outer outer_scales)
  show ?thesis
  proof
    assume W: "W \<in> complement A (Suc k)"
    note i = kraus_space_image[OF W]
    from i[OF unitary_and_lineD(5)[OF K] unitary_and_lineD(5)[OF K]] i[OF unitary_and_lineD(5)[OF K] unitary_and_lineD(6)[OF K]]
      i[OF unitary_and_lineD(6)[OF K] unitary_and_lineD(5)[OF K]] i[OF unitary_and_lineD(6)[OF K] unitary_and_lineD(6)[OF K]]
    show "V ** W ** adj V \<in> complement A k \<and> outer (V *v (W *v x)) (V *v x) \<in> complement A k \<and>
      outer (V *v x) (V *v (adj W *v x)) \<in> complement A k \<and> mscale (cinner x (W *v x)) (outer (V *v x) (V *v x)) \<in> complement A k" unfolding r l b by blast
  next
    assume h: "V ** W ** adj V \<in> complement A k \<and> outer (V *v (W *v x)) (V *v x) \<in> complement A k \<and>
      outer (V *v x) (V *v (adj W *v x)) \<in> complement A k \<and> mscale (cinner x (W *v x)) (outer (V *v x) (V *v x)) \<in> complement A k"
    note add = mspace.subspace_add[OF subspace_perp] and scale = mspace.subspace_scale[OF subspace_perp]
    have "A i ** W ** adj (A j) \<in> complement A k" for i j
    proof -
      obtain a b c d where i: "A i = mscale a V + mscale b ?L" and j: "A j = mscale c V + mscale d ?L" using unitary_and_lineD(7)[OF K] by metis
      have "A i ** W ** adj (A j) = mscale (a * cnj c) (V ** W ** adj V) + mscale (a * cnj d) (V ** W ** adj ?L)
          + (mscale (b * cnj c) (?L ** W ** adj V) + mscale (b * cnj d) (?L ** W ** adj ?L))"
        unfolding i j by (simp add: mult_add mult_mscale adj_add mspace.scale_scale mspace.scale_right_distrib mult_ac add_ac)
      also have "\<dots> \<in> complement A k" unfolding r l b by (intro add) (rule scale, use h in blast)+
      finally show ?thesis .
    qed
    thus "W \<in> complement A (Suc k)" unfolding perp_power_system_Suc by blast
  qed
qed

lemma crossing_criterion:
  fixes W :: "complex ^ 'd::finite ^ 'd"
  assumes x: "cinner x x = 1" and z: "cinner x (W *v x) = 0" "\<And>a b. cinner x a = 0 \<Longrightarrow> cinner x b = 0 \<Longrightarrow> cinner a (W *v b) = 0"
  shows "W \<in> crossing x" "W = outer x (adj W *v x) + outer (W *v x) x"
proof -
  have 1: "cinner x (adj W *v x) = 0" unfolding cinner_adj_right by (rule cinner_zero_flip[OF z(1)])
  have 2: "W = outer x (adj W *v x) + outer (W *v x) x"
  proof (rule matrix_eq[THEN iffD2], rule allI)
    fix v
    let ?b = "v - cinner x v *s x"
    have b: "cinner x ?b = 0" by (rule unit_part[OF x])
    let ?y = "W *v ?b - cinner x (W *v ?b) *s x"
    have y: "cinner x ?y = 0" by (rule unit_part[OF x])
    have "cinner ?y ?y = cinner ?y (W *v ?b) - cinner x (W *v ?b) * cinner ?y x" by (simp only: cinner_diff(2) cinner_scale_right)
    hence "cinner ?y ?y = 0" using z(2)[OF y b] cinner_zero_flip[OF y] by simp
    hence "W *v ?b = cinner x (W *v ?b) *s x" by (simp add: cinner_self_zero)
    moreover have "cinner x (W *v ?b) = cinner (adj W *v x) v"
    proof -
      have "cinner x (W *v ?b) = cinner (adj W *v x) ?b" by (rule cinner_adj_left[symmetric])
      also have "\<dots> = cinner (adj W *v x) v - cinner x v * cinner (adj W *v x) x" by (simp only: cinner_diff(2) cinner_scale_right)
      finally show ?thesis unfolding cinner_zero_flip[OF 1] by simp
    qed
    ultimately have a: "W *v ?b = cinner (adj W *v x) v *s x" by simp
    have b': "W *v v = W *v ?b + cinner x v *s (W *v x)" by (simp add: matrix_vector_linear)
    show "W *v v = (outer x (adj W *v x) + outer (W *v x) x) *v v" unfolding matrix_vector_linear(1) cinner_outer using b'[unfolded a] .
  qed
  thus "W = outer x (adj W *v x) + outer (W *v x) x" .
  show "W \<in> crossing x" by (subst 2) (rule crossingI[OF 1 z(1)])
qed

lemma crossing_diagonal: "cinner x x = 1 \<Longrightarrow> W \<in> crossing x \<Longrightarrow> cinner x (W *v x) = 0" for x :: "complex ^ 'd::finite"
proof -
  assume x: "cinner x x = 1" and W: "W \<in> crossing x"
  obtain r s where rs: "cinner x r = 0" "cinner x s = 0" "W = outer x r + outer s x" using W unfolding crossing_def by blast
  show ?thesis unfolding rs(3) using rs(2) cinner_zero_flip[OF rs(1)] by (simp add: matrix_vector_linear cinner_outer cinner_plus cinner_scale_right)
qed

lemma dim_zero: "2 \<le> mspace.dim S \<Longrightarrow> \<exists>W\<in>S. W \<noteq> 0" for S :: "(complex ^ 'd::finite ^ 'd) set"
proof (rule ccontr)
  assume d: "2 \<le> mspace.dim S" and n: "\<not> ?thesis"
  have "S \<subseteq> {0}" using n by blast
  hence "S \<subseteq> mspace.span {0}" using mspace.span_superset by (rule subset_trans)
  hence "mspace.dim S \<le> card {0 :: complex ^ 'd ^ 'd}" by (intro mspace.dim_le_card) simp_all
  thus False using d by simp
qed

lemma unitary_and_line_moves:
  assumes K: "unitary_and_line A V x"
  shows "cinner (V *v a) (V *v b) = cinner a b" "cinner a (V *v b) = cinner (adj V *v a) b" "V *v (adj V *v a) = a" "adj V *v (V *v a) = a"
    "trace (V ** W ** adj V) = trace W" "cinner a ((V ** W ** adj V) *v b) = cinner (adj V *v a) (W *v (adj V *v b))"
proof -
  note VV = unitary_and_lineD(3)[OF K] and VV' = unitary_and_lineD(4)[OF K]
  show "cinner (V *v a) (V *v b) = cinner a b" using VV by (simp add: cinner_adj_right[symmetric] matrix_vector_mul_assoc)
  show move: "cinner a (V *v b) = cinner (adj V *v a) b" for a b by (simp add: cinner_adj_left)
  show "V *v (adj V *v a) = a" "adj V *v (V *v a) = a" by (simp_all add: matrix_vector_mul_assoc VV VV')
  show "trace (V ** W ** adj V) = trace W" by (metis trace_cyclic matrix_mul_assoc VV matrix_mul_rid)
  show "cinner a ((V ** W ** adj V) *v b) = cinner (adj V *v a) (W *v (adj V *v b))" by (simp only: matrix_vector_mul_assoc[symmetric] move)
qed

lemma unitary_and_line_first:
  assumes K: "unitary_and_line A V x"
  shows "W \<in> complement A 1 \<longleftrightarrow> trace W = 0 \<and> cinner x (W *v x) = 0"
proof -
  have S: "Suc 0 = 1" by simp
  show ?thesis using unitary_and_line_step[OF K, of W 0] unfolding S complement_trace unitary_and_line_moves(5)[OF K] trace_outer trace_scaled unitary_and_line_moves(1)[OF K]
    by (auto simp: cinner_adj_left unitary_and_lineD(2)[OF K])
qed

lemma unitary_and_line_second:
  assumes K: "unitary_and_line A V x" and y_def: "y = adj V *v x"
  shows "W \<in> complement A 2 \<longleftrightarrow> trace W = 0 \<and> cinner x (W *v x) = 0 \<and> cinner y (W *v y) = 0 \<and> (cinner y x = 0 \<or> cinner y (W *v x) = 0 \<and> cinner x (W *v y) = 0)"
proof -
  have S: "Suc 1 = 2" by simp
  note step = unitary_and_line_step[OF K] and N1 = unitary_and_line_first[OF K] and xx = unitary_and_lineD(2)[OF K]
  note iso = unitary_and_line_moves(1)[OF K] and move = unitary_and_line_moves(2)[OF K] and VaV = unitary_and_line_moves(3,4)[OF K]
  note trV = unitary_and_line_moves(5)[OF K] and rot = unitary_and_line_moves(6)[OF K]
  have Vy: "V *v y = x" unfolding y_def VaV ..
  have xf: "cinner x (V *v x) = cinner y x" unfolding move y_def ..
  have 1: "cinner x ((V ** W ** adj V) *v x) = cinner y (W *v y)" unfolding rot y_def ..
  have 2: "trace (outer (V *v (W *v x)) (V *v x)) = cinner x (W *v x)" "trace (outer (V *v x) (V *v (adj W *v x))) = cinner x (W *v x)"
    unfolding trace_outer iso by (simp_all add: cinner_adj_left)
  have 3: "cinner x (outer (V *v (W *v x)) (V *v x) *v x) = cinner (V *v x) x * cinner y (W *v x)"
    unfolding cinner_outer cinner_scale_right move[of x] y_def ..
  have 4: "cinner x (outer (V *v x) (V *v (adj W *v x)) *v x) = cinner x (W *v y) * cinner y x"
  proof -
    have "cinner (V *v (adj W *v x)) x = cinner (adj W *v x) y" using iso[of "adj W *v x" y] unfolding Vy .
    thus ?thesis unfolding cinner_outer cinner_scale_right xf by (simp add: cinner_adj_left)
  qed
  have 5: "cinner (V *v x) x = 0 \<longleftrightarrow> cinner y x = 0" using xf cinner_zero_flip by metis
  show ?thesis using step[of W 1] unfolding S N1 trV 1 2 3 4 using 5 by (auto simp: trace_scaled matrix_vector_linear cinner_scale_right)
qed

lemma unitary_and_line_third:
  assumes K: "unitary_and_line A V x" and y_def: "y = adj V *v x" and z_def: "z = adj V *v y" and o: "cinner y x = 0"
  shows "W \<in> complement A 3 \<longleftrightarrow> W \<in> complement A 2 \<and> cinner z (W *v z) = 0 \<and> cinner x z * cinner z (W *v x) = 0 \<and> cinner z x * cinner x (W *v z) = 0"
proof -
  have S: "Suc 2 = 3" by simp
  note step = unitary_and_line_step[OF K] and N1 = unitary_and_line_first[OF K] and xx = unitary_and_lineD(2)[OF K]
  note iso = unitary_and_line_moves(1)[OF K] and move = unitary_and_line_moves(2)[OF K] and VaV = unitary_and_line_moves(3,4)[OF K]
  note trV = unitary_and_line_moves(5)[OF K] and rot = unitary_and_line_moves(6)[OF K]
  have Vy: "V *v y = x" unfolding y_def VaV ..
  have xf: "cinner x (V *v x) = cinner y x" unfolding move y_def ..
  note N2 = unitary_and_line_second[OF K y_def]
  have Vz: "V *v z = y" unfolding z_def VaV ..
  have fy: "cinner (V *v x) y = cinner x z" using iso[of x z] unfolding Vz .
  have yf: "cinner y (V *v x) = cinner z x" using iso[of z x] unfolding Vz .
  have 1: "cinner x ((V ** W ** adj V) *v x) = cinner y (W *v y)" "cinner y ((V ** W ** adj V) *v y) = cinner z (W *v z)" unfolding rot y_def z_def by simp_all
  have 2: "trace (outer (V *v (W *v x)) (V *v x)) = cinner x (W *v x)" "trace (outer (V *v x) (V *v (adj W *v x))) = cinner x (W *v x)"
    unfolding trace_outer iso by (simp_all add: cinner_adj_left)
  have fx: "cinner (V *v x) x = 0" "cinner x (V *v x) = 0" using xf o cinner_zero_flip by metis+
  have 3: "cinner x (outer (V *v (W *v x)) (V *v x) *v x) = 0" "cinner x (outer (V *v x) (V *v (adj W *v x)) *v x) = 0"
    unfolding cinner_outer cinner_scale_right fx by simp_all
  have 4: "cinner y (outer (V *v (W *v x)) (V *v x) *v y) = cinner x z * cinner z (W *v x)"
    unfolding cinner_outer cinner_scale_right fy using iso[of z "W *v x"] unfolding Vz by simp
  have 5: "cinner y (outer (V *v x) (V *v (adj W *v x)) *v y) = cinner z x * cinner x (W *v z)"
  proof -
    have "cinner (V *v (adj W *v x)) y = cinner (adj W *v x) z" using iso[of "adj W *v x" z] unfolding Vz .
    thus ?thesis unfolding cinner_outer cinner_scale_right yf by (simp add: cinner_adj_left)
  qed
  show ?thesis using step[of W 2] unfolding S N2 trV 1 2 3 4 5 using o by (auto simp: trace_scaled matrix_vector_linear cinner_scale_right)
qed

text \<open>Let $y=V^*x$. The sequence depends on whether $y$ is parallel to $x$, orthogonal to $x$, or neither.\<close>

lemma unitary_and_line_parallel:
  assumes K: "unitary_and_line A V x" and y: "adj V *v x = c *s x"
  shows "complement A 2 = complement A 1"
proof -
  have "complement A 1 \<subseteq> complement A 2"
  proof
    fix W assume "W \<in> complement A 1"
    thus "W \<in> complement A 2" unfolding unitary_and_line_first[OF K] unitary_and_line_second[OF K refl] y by (simp add: matrix_vector_linear cinner_scale_left cinner_scale_right)
  qed
  thus ?thesis using complement_decreasing[OF unitary_and_lineD(1)[OF K], of 1 2] by auto
qed

lemma unitary_and_line_oblique:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and y_def: "y = adj V *v x" and no: "cinner y x \<noteq> 0" and nyx: "\<And>c. y \<noteq> c *s x"
    and n: "cinner n n = 1" "cinner x n = 0" "cinner y n = 0"
  shows "complement A 2 \<subseteq> crossing n" "\<exists>c. V *v n = c *s n \<Longrightarrow> complement A 3 = complement A 2" "\<not> (\<exists>c. V *v n = c *s n) \<Longrightarrow> complement A 3 = {0}"
proof -
  note ch = unitary_and_lineD(1)[OF K] and xx = unitary_and_lineD(2)[OF K] and VV = unitary_and_lineD(3)[OF K] and VV' = unitary_and_lineD(4)[OF K]
  have S: "Suc 0 = 1" "Suc 1 = 2" "Suc 2 = 3" "Suc 3 = 4" by simp_all
  note step = unitary_and_line_step[OF K]
  have sub: "complement A 2 \<subseteq> complement A 1" "complement A 3 \<subseteq> complement A 2" "complement A 4 \<subseteq> complement A 3" by (rule complement_decreasing[OF ch], simp)+
  have x0: "x \<noteq> 0" using xx by auto
  note iso = unitary_and_line_moves(1)[OF K] and move = unitary_and_line_moves(2)[OF K] and VaV = unitary_and_line_moves(3,4)[OF K]
  define f where "f = V *v x"
  have Vy: "V *v y = x" unfolding y_def VaV ..
  have yy: "cinner y y = 1" using iso[of y y] unfolding Vy xx by simp
  have y0: "y \<noteq> 0" using yy by auto
  have xf: "cinner x f = cinner y x" unfolding f_def move y_def ..
  note rot = unitary_and_line_moves(6)[OF K]
  note N2 = unitary_and_line_second[OF K y_def]
  note N1 = unitary_and_line_first[OF K]
  have n': "cinner n x = 0" "cinner n y = 0" using n cinner_zero_flip by blast+
  have n0: "n \<noteq> 0" using n(1) by auto
  have span: "\<exists>c d. v = c *s x + d *s y" if v: "cinner n v = 0" for v by (rule spanned_by_two[OF n0 n' v x0 nyx])
  have cr: "W \<in> crossing n" if W: "W \<in> complement A 2" for W
  proof -
    have z: "cinner x (W *v x) = 0" "cinner y (W *v y) = 0" "cinner y (W *v x) = 0" "cinner x (W *v y) = 0" using W no unfolding N2 by blast+
    have pl: "cinner a (W *v b) = 0" if ab: "cinner n a = 0" "cinner n b = 0" for a b
    proof -
      obtain s t u v where "a = s *s x + t *s y" "b = u *s x + v *s y" using span[OF ab(1)] span[OF ab(2)] by blast
      thus ?thesis by (simp add: matrix_vector_linear cinner_plus cinner_scale_left cinner_scale_right z)
    qed
    obtain u where u: "cinner u u = 1" "cinner n u = 0" "cinner x u = 0" and e: "\<And>v. v = cinner n v *s n + cinner x v *s x + cinner u v *s u"
      using third_vector[OF n(1) xx n'(1)] by blast
    have "trace (mat 1 ** W ** adj (mat 1)) = 0" using W unfolding N2 by simp
    hence "cinner n (W *v n) = 0" unfolding trace_coordinates[OF e] using pl[OF n'(1) n'(1)] pl[OF u(2) u(2)] u n n' xx cinner_zero_flip[OF u(2)] cinner_zero_flip[OF u(3)] by simp
    from crossing_criterion(1)[OF n(1) this pl] show ?thesis .
  qed
  show "complement A 2 \<subseteq> crossing n" using cr by blast
  show "complement A 3 = complement A 2" if h: "\<exists>c. V *v n = c *s n"
  proof -
    obtain c where c: "V *v n = c *s n" using h by blast
    have im: "\<exists>k. M *v n = k *s (c *s n)" and im': "\<exists>k l. M = mscale k V + mscale l (outer f x)" if M: "M \<in> kraus_space A" for M
    proof -
      show 1: "\<exists>k l. M = mscale k V + mscale l (outer f x)" using M
      proof (induction rule: kraus_space_induct)
        case zero show ?case by (intro exI[of _ 0]) simp
      next
        case (step a i N)
        obtain b d where i: "A i = mscale b V + mscale d (outer (V *v x) x)" using unitary_and_lineD(7)[OF K] by blast
        obtain k l where N: "N = mscale k V + mscale l (outer f x)" using step by blast
        have "mscale a (A i) + N = mscale (a * b + k) V + mscale (a * d + l) (outer f x)" unfolding i N f_def by (simp add: vec_eq_iff algebra_simps)
        thus ?case by blast
      qed
      then obtain k l where "M = mscale k V + mscale l (outer f x)" by blast
      hence "M *v n = k *s (c *s n)" by (simp add: matrix_vector_linear cinner_outer n c)
      thus "\<exists>k. M *v n = k *s (c *s n)" by blast
    qed
    have cc: "cinner (c *s n) (c *s n) = 1" unfolding c[symmetric] iso by (rule n(1))
    have p: "pure_image A n (c *s n)" unfolding pure_image_def
    proof (intro conjI ballI n0 cc)
      fix M assume M: "M \<in> kraus_space A"
      obtain k where k: "M *v n = k *s (c *s n)" using im[OF M] by blast
      thus "M *v n = cinner (c *s n) (M *v n) *s (c *s n)" unfolding k cinner_scale_right[of _ k] cc by simp
    qed
    have "separated A n v" if v: "cinner n v = 0" for v
      unfolding separated_def
    proof (intro ballI)
      fix M N assume M: "M \<in> kraus_space A" "N \<in> kraus_space A"
      obtain k where k: "M *v n = k *s (V *v n)" using im[OF M(1)] unfolding c by blast
      obtain a b where N: "N = mscale a V + mscale b (outer f x)" using im'[OF M(2)] by blast
      have "N *v v = V *v (a *s v + (b * cinner x v) *s x)" unfolding N by (simp add: matrix_vector_linear cinner_outer f_def vec.scale_scale)
      thus "cinner (M *v n) (N *v v) = 0" unfolding k by (simp only: cinner_scale_left iso cinner_plus cinner_scale_right v n' mult_zero_right add_0_left)
    qed
    hence s: "splits A n" unfolding splits_def using ch n(1) by blast
    from fixed_line_crossing[OF s p, of 3] have "complement A 2 \<subseteq> complement A 3" using cr by blast
    thus ?thesis using sub(2) by blast
  qed
  show "complement A 3 = {0}" if Vn: "\<not> (\<exists>c. V *v n = c *s n)"
  proof -
    obtain u where u: "cinner u u = 1" "cinner n u = 0" "cinner x u = 0" and e: "\<And>v. v = cinner n v *s n + cinner x v *s x + cinner u v *s u"
      using third_vector[OF n(1) xx n'(1)] by blast
    let ?t = "V *v n - cinner n (V *v n) *s n" and ?m = "V *v u - cinner n (V *v u) *s n"
    have t: "cinner n ?t = 0" and m: "cinner n ?m = 0" by (rule unit_part[OF n(1)])+
    have t0: "?t \<noteq> 0" using Vn by auto
    have proj: "cinner (V *v v) b = cinner (V *v v - cinner n (V *v v) *s n) b" if "cinner n b = 0" for v b using that by (simp add: cinner_diff cinner_scale_left)
    have tt: "cinner ?t (V *v n) \<noteq> 0"
    proof -
      have "cinner (V *v n) ?t = cinner ?t ?t" by (rule proj[OF t])
      hence "cinner (V *v n) ?t \<noteq> 0" using t0 by (simp add: cinner_self_zero)
      thus ?thesis using cinner_zero_flip by blast
    qed
    have mt: "?m \<noteq> \<rho> *s ?t" for \<rho>
    proof
      assume h: "?m = \<rho> *s ?t"
      define \<kappa> where "\<kappa> = cinner n (V *v u) - \<rho> * cinner n (V *v n)"
      have "V *v (u - \<rho> *s n) = \<kappa> *s n" using h unfolding \<kappa>_def by (simp add: matrix_vector_linear vec_eq_iff algebra_simps)
      hence "cinner (u - \<rho> *s n) y = cinner (\<kappa> *s n) x" using iso[of "u - \<rho> *s n" y] unfolding Vy by simp
      hence "cinner u y = 0" by (simp add: cinner_diff cinner_scale_left n')
      hence "y = cinner x y *s x" using e[of y] n'(2) by simp
      thus False using nyx by blast
    qed
    obtain b where b: "cinner n b = 0" "cinner (V *v n) b = 0" "cinner (V *v u) b \<noteq> 0"
    proof -
      let ?b = "?m - (cinner ?t ?m / cinner ?t ?t) *s ?t"
      have tt': "cinner ?t ?t \<noteq> 0" using t0 by (simp add: cinner_self_zero)
      have 1: "cinner n ?b = 0" by (simp only: cinner_diff(2)[of n ?m] cinner_scale_right t m) simp
      have 2: "cinner ?t ?b = 0" using tt' by (simp only: cinner_diff(2)[of ?t ?m] cinner_scale_right) simp
      have "?b \<noteq> 0" using mt[of "cinner ?t ?m / cinner ?t ?t"] by simp
      hence 3: "cinner ?b ?b \<noteq> 0" by (simp add: cinner_self_zero)
      have "cinner ?b ?b = cinner ?m ?b - cnj (cinner ?t ?m / cinner ?t ?t) * cinner ?t ?b" by (simp only: cinner_diff(1)[of ?m] cinner_scale_left)
      hence "cinner ?m ?b \<noteq> 0" using 2 3 by simp
      thus ?thesis using that[of ?b] 1 2 proj[OF 1, of n] proj[OF 1, of u] by simp
    qed
    have half: "adj W *v n = 0" if W: "W \<in> complement A 3" for W
    proof -
      note W3 = W[folded S(3), unfolded step]
      have cW: "W \<in> crossing n" using cr W sub(2) by blast
      let ?p = "adj W *v n"
      define q where "q = W *v n"
      have nn: "cinner n (W *v n) = 0" by (rule crossing_diagonal[OF n(1) cW])
      have np: "cinner n ?p = 0" unfolding cinner_adj_right by (rule cinner_zero_flip[OF nn])
      have We: "W = outer n ?p + outer q n" unfolding q_def by (rule crossing_criterion(2)[OF n(1) nn crossing_entry[OF cW]])
      have Wv: "W *v v = cinner ?p v *s n + cinner n v *s q" for v by (subst We) (simp only: matrix_vector_linear(1) cinner_outer)
      have "outer (V *v (W *v x)) (V *v x) \<in> crossing n" using W3 cr by blast
      from crossing_entry[OF this t n'(1)] have "cinner (V *v x) x * (cinner ?p x * cinner ?t (V *v n)) = 0"
        by (simp add: cinner_outer cinner_scale_right Wv n' matrix_vector_linear(5))
      moreover have "cinner (V *v x) x \<noteq> 0" using no xf cinner_zero_flip unfolding f_def by metis
      ultimately have px: "cinner ?p x = 0" using tt by simp
      have pu: "?p = cinner u ?p *s u" using e[of ?p] np cinner_zero_flip[OF px] by simp
      have "V ** W ** adj V \<in> crossing n" using W3 cr by blast
      from crossing_entry[OF this t b(1)] have "cinner (adj V *v ?t) (W *v (adj V *v b)) = 0" unfolding rot .
      moreover have "cinner n (adj V *v b) = 0" unfolding cinner_adj_right by (rule b(2))
      ultimately have "cinner ?p (adj V *v b) * cinner (adj V *v ?t) n = 0" unfolding Wv by (simp add: cinner_scale_right)
      moreover have "cinner (adj V *v ?t) n \<noteq> 0" using tt unfolding cinner_adj_left .
      ultimately have "cinner ?p (adj V *v b) = 0" by simp
      hence "cnj (cinner u ?p) * cinner (V *v u) b = 0" by (subst (asm) pu) (simp only: cinner_scale_left cinner_adj_right[of u V b])
      hence "cinner u ?p = 0" using b(3) by simp
      thus ?thesis using pu by simp
    qed
    have "W = 0" if W: "W \<in> complement A 3" for W
    proof -
      have cW: "W \<in> crossing n" using cr W sub(2) by blast
      have w: "W *v n = 0" using half[OF perp_power_system_adj[OF W]] by simp
      have "W = outer n (adj W *v n) + outer (W *v n) n" by (rule crossing_criterion(2)[OF n(1) crossing_diagonal[OF n(1) cW] crossing_entry[OF cW]])
      hence "W = outer n 0 + outer 0 n" unfolding half[OF W] w .
      thus ?thesis by (simp only: outer_zeros add_0_left)
    qed
    thus ?thesis using mspace.subspace_0[OF subspace_perp] by blast
  qed
qed

lemma unitary_and_line_orthogonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and y_def: "y = adj V *v x" and z_def: "z = adj V *v y" and o: "cinner y x = 0" and n: "cinner n n = 1" "cinner x n = 0" "cinner y n = 0"
  shows "cinner x z = 0 \<or> cinner n z = 0 \<Longrightarrow> complement A 3 = complement A 2" "cinner x z \<noteq> 0 \<Longrightarrow> cinner n z \<noteq> 0 \<Longrightarrow> complement A 3 \<subseteq> crossing y"
    "cinner x z \<noteq> 0 \<Longrightarrow> cinner n z \<noteq> 0 \<Longrightarrow> complement A 4 = {0}"
proof -
  note ch = unitary_and_lineD(1)[OF K] and xx = unitary_and_lineD(2)[OF K] and VV = unitary_and_lineD(3)[OF K] and VV' = unitary_and_lineD(4)[OF K]
  have S: "Suc 0 = 1" "Suc 1 = 2" "Suc 2 = 3" "Suc 3 = 4" by simp_all
  note step = unitary_and_line_step[OF K]
  have sub: "complement A 2 \<subseteq> complement A 1" "complement A 3 \<subseteq> complement A 2" "complement A 4 \<subseteq> complement A 3" by (rule complement_decreasing[OF ch], simp)+
  have x0: "x \<noteq> 0" using xx by auto
  note iso = unitary_and_line_moves(1)[OF K] and move = unitary_and_line_moves(2)[OF K] and VaV = unitary_and_line_moves(3,4)[OF K]
  define f where "f = V *v x"
  have Vy: "V *v y = x" unfolding y_def VaV ..
  have yy: "cinner y y = 1" using iso[of y y] unfolding Vy xx by simp
  have y0: "y \<noteq> 0" using yy by auto
  have xf: "cinner x f = cinner y x" unfolding f_def move y_def ..
  note rot = unitary_and_line_moves(6)[OF K]
  note N2 = unitary_and_line_second[OF K y_def]
  note N1 = unitary_and_line_first[OF K]
  have xy: "cinner x y = 0" by (rule cinner_zero_flip[OF o])
  have n': "cinner n x = 0" "cinner n y = 0" using n cinner_zero_flip by blast+
  have e: "v = cinner x v *s x + cinner y v *s y + cinner n v *s n" for v
  proof -
    define b where "b i = (if i = 1 then x else if i = 2 then y else n)" for i :: 3
    have b: "orthonormal b" unfolding orthonormal_def forall_3 b_def using xx yy o xy n n' by simp
    have "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
    from orthonormal_expansion[OF b this, of v] show ?thesis unfolding b_def by simp
  qed
  have nn: "cinner n (W *v n) = 0" if W: "W \<in> complement A 2" for W
  proof -
    have "trace (mat 1 ** W ** adj (mat 1)) = 0" using W unfolding N2 by simp
    thus ?thesis using W unfolding N2 trace_coordinates[OF e] by (simp add: n n' xx yy o xy)
  qed
  have Vz: "V *v z = y" unfolding z_def VaV ..
  have yz: "cinner y z = 0" using iso[of y z] xy unfolding Vy Vz by simp
  have ze: "z = cinner x z *s x + cinner n z *s n" using e[of z] yz by simp
  have fy: "cinner (V *v x) y = cinner x z" using iso[of x z] unfolding Vz .
  have yf: "cinner y (V *v x) = cinner z x" using iso[of z x] unfolding Vz .
  note N3 = unitary_and_line_third[OF K y_def z_def o]
  show "complement A 3 = complement A 2" if h: "cinner x z = 0 \<or> cinner n z = 0"
  proof -
    have "complement A 2 \<subseteq> complement A 3"
    proof
      fix W assume W: "W \<in> complement A 2"
      have x1: "cinner x (W *v x) = 0" using W unfolding N2 by blast
      from h show "W \<in> complement A 3"
      proof
        assume h: "cinner x z = 0"
        have "z = cinner n z *s n" using ze h by simp
        hence "cinner z (W *v z) = cnj (cinner n z) * (cinner n z * cinner n (W *v n))" by (metis cinner_scale_left cinner_scale_right matrix_vector_linear(5))
        thus ?thesis unfolding N3 using W h cinner_zero_flip[OF h] nn[OF W] by simp
      next
        assume h: "cinner n z = 0"
        have zx: "z = cinner x z *s x" using ze h by simp
        have "cinner z (W *v z) = cnj (cinner x z) * (cinner x z * cinner x (W *v x))" using zx by (metis cinner_scale_left cinner_scale_right matrix_vector_linear(5))
        moreover have "cinner z (W *v x) = cnj (cinner x z) * cinner x (W *v x)" using zx by (metis cinner_scale_left)
        moreover have "cinner x (W *v z) = cinner x z * cinner x (W *v x)" using zx by (metis cinner_scale_right matrix_vector_linear(5))
        ultimately show ?thesis unfolding N3 using W x1 by simp
      qed
    qed
    thus ?thesis using sub(2) by blast
  qed
  have crossing_third: "complement A 3 \<subseteq> crossing y \<and> complement A 4 = {0}" if h: "cinner x z \<noteq> 0" "cinner n z \<noteq> 0"
  proof -
    note xz = h(1) and nz = h(2)
    have zx: "cinner z x \<noteq> 0" using xz cinner_zero_flip by blast
    have cr: "W \<in> crossing y" if W: "W \<in> complement A 3" for W
    proof -
      have W2: "W \<in> complement A 2" and a: "cinner z (W *v x) = 0" and b: "cinner x (W *v z) = 0" using W xz zx unfolding N3 by simp_all
      have x1: "cinner x (W *v x) = 0" and y1: "cinner y (W *v y) = 0" using W2 unfolding N2 by blast+
      have "cinner (cinner x z *s x + cinner n z *s n) (W *v x) = 0" using a ze by simp
      hence nx: "cinner n (W *v x) = 0" using nz x1 by (simp add: cinner_plus cinner_scale_left)
      have "cinner x (W *v (cinner x z *s x + cinner n z *s n)) = 0" using b ze by simp
      hence xn: "cinner x (W *v n) = 0" using nz x1 by (simp add: cinner_plus cinner_scale_right matrix_vector_linear)
      show ?thesis
      proof (rule crossing_criterion(1)[OF yy y1])
        fix a b assume ab: "cinner y a = 0" "cinner y b = 0"
        have "a = cinner x a *s x + cinner n a *s n" "b = cinner x b *s x + cinner n b *s n" using e[of a] e[of b] ab by simp_all
        moreover have "cinner (cinner x a *s x + cinner n a *s n) (W *v (cinner x b *s x + cinner n b *s n)) = 0"
          by (simp add: matrix_vector_linear cinner_plus cinner_scale_left cinner_scale_right x1 nx xn nn[OF W2])
        ultimately show "cinner a (W *v b) = 0" by simp
      qed
    qed
    have half: "adj W *v y = 0" if W: "W \<in> complement A 4" for W
    proof -
      note W4 = W[folded S(4), unfolded step]
      have cW: "W \<in> crossing y" using cr W sub(3) by blast
      let ?p = "adj W *v y"
      define q where "q = W *v y"
      have y1: "cinner y (W *v y) = 0" by (rule crossing_diagonal[OF yy cW])
      have yp: "cinner y ?p = 0" unfolding cinner_adj_right by (rule cinner_zero_flip[OF y1])
      have We: "W = outer y ?p + outer q y" unfolding q_def by (rule crossing_criterion(2)[OF yy y1 crossing_entry[OF cW]])
      have Wv: "W *v v = cinner ?p v *s y + cinner y v *s q" for v by (subst We) (simp only: matrix_vector_linear(1) cinner_outer)
      have px: "cinner ?p x = 0"
      proof (rule ccontr)
        assume h: "cinner ?p x \<noteq> 0"
        have c2: "outer (V *v (W *v x)) (V *v x) \<in> crossing y" using W4 cr by blast
        have "cinner (V *v x) b = 0" if b: "cinner y b = 0" for b
        proof -
          have "cinner x (outer (V *v (W *v x)) (V *v x) *v b) = 0" by (rule crossing_entry[OF c2 o b])
          thus ?thesis using h unfolding Wv by (simp add: cinner_outer cinner_scale_right o xy matrix_vector_linear(5) Vy xx)
        qed
        hence "V *v x = cinner y (V *v x) *s y" using e[of "V *v x"] o n(3) cinner_zero_flip[of "V *v x"] by simp
        hence "adj V *v (V *v x) = cinner y (V *v x) *s z" unfolding z_def by (metis matrix_vector_linear(5))
        hence xz': "x = cinner y (V *v x) *s z" unfolding VaV .
        hence "cinner n x = cinner y (V *v x) * cinner n z" by (metis cinner_scale_right)
        hence "cinner y (V *v x) = 0" using n'(1) nz by simp
        hence "x = 0" using xz' by (metis vec.scale_zero_left)
        thus False using x0 by blast
      qed
      have pn: "?p = cinner n ?p *s n" using e[of ?p] yp cinner_zero_flip[OF px] by simp
      have "V ** W ** adj V \<in> crossing y" using W4 cr by blast
      from crossing_entry[OF this o n(3)] have "cinner y (W *v (adj V *v n)) = 0" unfolding rot y_def[symmetric] .
      hence "cinner ?p (adj V *v n) = 0" unfolding cinner_adj_left .
      hence "cnj (cinner n ?p) * cinner n (adj V *v n) = 0" by (subst (asm) pn) (simp only: cinner_scale_left)
      moreover have "cinner n (adj V *v n) \<noteq> 0"
      proof
        assume h: "cinner n (adj V *v n) = 0"
        have "cinner y (adj V *v n) = 0" unfolding cinner_adj_right Vy by (rule n(2))
        hence vx: "adj V *v n = cinner x (adj V *v n) *s x" using e[of "adj V *v n"] h by simp
        have "cinner z (adj V *v n) = 0" unfolding cinner_adj_right Vz by (rule n(3))
        hence "cinner x (adj V *v n) * cinner z x = 0" by (subst (asm) vx) (simp only: cinner_scale_right)
        hence "adj V *v n = 0" using vx zx by simp
        hence "n = 0" using VaV(1)[of n] by simp
        thus False using n(1) by simp
      qed
      ultimately have "cinner n ?p = 0" by simp
      thus ?thesis using pn by simp
    qed
    have "W = 0" if W: "W \<in> complement A 4" for W
    proof -
      have cW: "W \<in> crossing y" using cr W sub(3) by blast
      have w: "W *v y = 0" using half[OF perp_power_system_adj[OF W]] by simp
      have "W = outer y (adj W *v y) + outer (W *v y) y" by (rule crossing_criterion(2)[OF yy crossing_diagonal[OF yy cW] crossing_entry[OF cW]])
      hence "W = outer y 0 + outer 0 y" unfolding half[OF W] w .
      thus ?thesis by (simp only: outer_zeros add_0_left)
    qed
    hence "complement A 4 = {0}" using mspace.subspace_0[OF subspace_perp] by blast
    thus ?thesis using cr by blast
  qed
  show "cinner x z \<noteq> 0 \<Longrightarrow> cinner n z \<noteq> 0 \<Longrightarrow> complement A 3 \<subseteq> crossing y" "cinner x z \<noteq> 0 \<Longrightarrow> cinner n z \<noteq> 0 \<Longrightarrow> complement A 4 = {0}"
    using crossing_third by blast+
qed

theorem unitary_and_line_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes K: "unitary_and_line A V x" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2 \<or> complement A 4 = {0}"
proof (cases "\<exists>c. adj V *v x = c *s x")
  case True thus ?thesis using unitary_and_line_parallel[OF K] by blast
next
  case False
  hence nyx: "\<And>c. adj V *v x \<noteq> c *s x" by blast
  have "x \<noteq> 0" using unitary_and_lineD(2)[OF K] by auto
  from common_perp[OF this nyx] obtain n where n: "cinner n n = 1" "cinner x n = 0" "cinner (adj V *v x) n = 0" by blast
  show ?thesis
  proof (cases "cinner (adj V *v x) x = 0")
    case True thus ?thesis using unitary_and_line_orthogonal[OF K refl refl True n] by blast
  next
    case False
    thus ?thesis using unitary_and_line_oblique[OF K refl False nyx n] dim_zero[OF d] by blast
  qed
qed

end

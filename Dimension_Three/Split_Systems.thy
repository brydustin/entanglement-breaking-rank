theory Split_Systems
  imports Irreducible_Systems
begin

section \<open>Reducible systems on $M_3$\<close>

text \<open>A reducible channel has a unit vector $x$ with $\mathcal Kx\perp\mathcal Kx^\perp$. Then $N_1$ contains the crossing matrices
$xr^*+r'x^*$ with $r,r'\perp x$. The channel is rigid at $x$ if $0$ is the only element of $N_1$ that lives on $x^\perp$.\<close>

definition splits :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> complex ^ 3 \<Rightarrow> bool" where
  "splits A x \<longleftrightarrow> channel A \<and> cinner x x = 1 \<and> (\<forall>v. cinner x v = 0 \<longrightarrow> separated A x v)"

lemma splitsD:
  assumes "splits A x"
  shows "channel A" "cinner x x = 1" "\<And>v. cinner x v = 0 \<Longrightarrow> separated A x v" "x \<noteq> 0"
  using assms unfolding splits_def by auto

lemma reducible_splits:
  assumes ch: "channel A" and r: "reducible A"
  shows "\<exists>x. splits A x"
proof -
  obtain u where u: "u \<noteq> 0" "\<And>v. cinner u v = 0 \<Longrightarrow> separated A u v" using r unfolding reducible_def by blast
  obtain k :: real where k: "k \<noteq> 0" "cinner (k *\<^sub>R u) (k *\<^sub>R u) = 1" using unit_multiple[OF u(1)] by blast
  have "separated A (of_real k *s u) v" if v: "cinner (of_real k *s u) v = 0" for v
  proof -
    have "cinner u v = 0" using v k(1) by (simp add: cinner_scale_left)
    from u(2)[OF this] show ?thesis using separated_scale[of "of_real k" 1 A u v] k(1) by simp
  qed
  moreover have "cinner (of_real k *s u) (of_real k *s u) = 1" using k(2) by (simp only: vec_scaleR)
  ultimately show ?thesis using ch unfolding splits_def by blast
qed

definition crossing :: "complex ^ 'd::finite \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "crossing x = {W. \<exists>r s. cinner x r = 0 \<and> cinner x s = 0 \<and> W = outer x r + outer s x}"

lemma crossingI: "cinner x r = 0 \<Longrightarrow> cinner x s = 0 \<Longrightarrow> outer x r + outer s x \<in> crossing x"
  unfolding crossing_def by blast

lemma crossing_entry:
  assumes W: "W \<in> crossing x" and p: "cinner x p = 0" and q: "cinner x q = 0"
  shows "cinner p (W *v q) = 0"
proof -
  obtain r s where "W = outer x r + outer s x" using W unfolding crossing_def by blast
  thus ?thesis using q cinner_zero_flip[OF p] by (simp add: matrix_vector_linear cinner_outer cinner_plus cinner_scale_right)
qed

lemma crossing_in_first:
  assumes s: "splits A x"
  shows "crossing x \<subseteq> complement A 1"
proof
  fix W assume "W \<in> crossing x"
  then obtain r t where rt: "cinner x r = 0" "cinner x t = 0" and W: "W = outer x r + outer t x" unfolding crossing_def by blast
  have "outer x r \<in> complement A 1" "outer t x \<in> complement A 1"
    unfolding separated_iff by (rule splitsD(3)[OF s rt(1)], rule separated_sym[OF splitsD(3)[OF s rt(2)]])
  thus "W \<in> complement A 1" unfolding W by (rule mspace.subspace_add[OF subspace_perp])
qed

definition rigid :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> complex ^ 3 \<Rightarrow> bool" where
  "rigid A x \<longleftrightarrow> (\<forall>W\<in>complement A 1. W *v x = 0 \<longrightarrow> adj W *v x = 0 \<longrightarrow> W = 0)"

lemma adj_sub: "adj (M - N) = adj M - adj N" for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp add: adj_def vec_eq_iff)

lemma rigid_crossing:
  assumes s: "splits A x" and r: "rigid A x" and W: "W \<in> complement A 1" "cinner x (W *v x) = 0"
  shows "W \<in> crossing x" "W = outer x (adj W *v x) + outer (W *v x) x" "cinner x (adj W *v x) = 0"
proof -
  have 1: "cinner (adj W *v x) x = 0" using W(2) by (simp add: cinner_adj_left)
  show 2: "cinner x (adj W *v x) = 0" by (rule cinner_zero_flip[OF 1])
  let ?C = "outer x (adj W *v x) + outer (W *v x) x"
  have C: "?C \<in> crossing x" by (rule crossingI[OF 2 W(2)])
  have D: "W - ?C \<in> complement A 1" by (rule mspace.subspace_diff[OF subspace_perp W(1)]) (use crossing_in_first[OF s] C in blast)
  have a: "(W - ?C) *v x = 0" by (simp add: matrix_vector_linear cinner_outer 1 splitsD(2)[OF s])
  have adjC: "adj (W - ?C) = adj W - (outer (adj W *v x) x + outer x (W *v x))" by (simp add: adj_sub adj_add adj_outer)
  have b: "adj (W - ?C) *v x = 0" unfolding adjC using cinner_zero_flip[OF W(2)] by (simp add: matrix_vector_linear cinner_outer splitsD(2)[OF s])
  have "W - ?C = 0" using r D a b unfolding rigid_def by blast
  thus "W = ?C" by simp
  thus "W \<in> crossing x" using C by simp
qed

lemma crossing_invariant:
  assumes inv: "\<And>i j r s. cinner x r = 0 \<Longrightarrow> cinner x s = 0 \<Longrightarrow> outer (A i *v x) (A j *v r) + outer (A i *v s) (A j *v x) \<in> crossing x"
  shows "crossing x \<subseteq> complement A k"
proof (induction k)
  case 0
  have "trace (outer x r + outer s x) = 0" if "cinner x r = 0" "cinner x s = 0" for r s
    using that cinner_zero_flip[OF that(1)] by (simp add: trace_add trace_outer)
  thus ?case unfolding crossing_def by (auto simp: complement_trace simp del: power_system.simps)
next
  case (Suc k)
  show ?case
  proof
    fix W assume "W \<in> crossing x"
    then obtain r s where rs: "cinner x r = 0" "cinner x s = 0" and W: "W = outer x r + outer s x" unfolding crossing_def by blast
    have "A i ** W ** adj (A j) \<in> complement A k" for i j using inv[OF rs, of i j] Suc.IH unfolding W by (auto simp: mult_add sandwich_outer)
    thus "W \<in> complement A (Suc k)" unfolding perp_power_system_Suc by blast
  qed
qed

lemma crossing_invariant_end:
  assumes s: "splits A x" and r: "rigid A x" and c: "crossing x \<subseteq> complement A 3"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
proof (cases "\<exists>W\<in>complement A 2. cinner x (W *v x) \<noteq> 0")
  case True
  note ch = splitsD(1)[OF s]
  have c2: "crossing x \<subseteq> complement A 2" using c complement_decreasing[OF ch, of 2 3] by simp
  from True obtain W where W: "W \<in> complement A 2" "cinner x (W *v x) \<noteq> 0" by blast
  have sub: "complement A 2 \<subseteq> complement A 1" by (rule complement_decreasing[OF ch]) simp
  have "T \<in> complement A 2" if T: "T \<in> complement A 1" for T
  proof -
    let ?k = "cinner x (T *v x) / cinner x (W *v x)"
    have kW: "mscale ?k W \<in> complement A 2" by (rule mspace.subspace_scale[OF subspace_perp W(1)])
    have "T - mscale ?k W \<in> complement A 1" by (rule mspace.subspace_diff[OF subspace_perp T]) (use kW sub in blast)
    moreover have "cinner x ((T - mscale ?k W) *v x) = 0" using W(2) by (simp add: matrix_vector_linear cinner_diff cinner_scale_right)
    ultimately have "T - mscale ?k W \<in> complement A 2" using rigid_crossing(1)[OF s r] c2 by blast
    from mspace.subspace_add[OF subspace_perp this kW] show ?thesis by simp
  qed
  thus ?thesis using sub by blast
next
  case False
  note ch = splitsD(1)[OF s]
  have "complement A 2 \<subseteq> crossing x"
    using False rigid_crossing(1)[OF s r] complement_decreasing[OF ch, of 1 2] by auto
  thus ?thesis using c complement_decreasing[OF ch, of 2 3] by auto
qed

lemma fixed_line_crossing:
  assumes s: "splits A x" and p: "pure_image A x (c *s x)"
  shows "crossing x \<subseteq> complement A k"
proof (rule crossing_invariant)
  fix i j u v assume u: "cinner x u = 0" and v: "cinner x v = 0"
  have c: "c \<noteq> 0" using pure_imageD(2)[OF p] by auto
  have o: "cinner x (A j *v w) = 0" if w: "cinner x w = 0" for w j
    using splitsD(3)[OF s w] separated_images[OF splitsD(1)[OF s] p] kraus_in_space[of A j] c by (auto simp: cinner_scale_left)
  have im: "A j *v x = (cinner (c *s x) (A j *v x) * c) *s x" for j using pure_imageD(3)[OF p kraus_in_space, of j] by (simp only: vec.scale_scale)
  let ?k = "\<lambda>j. cinner (c *s x) (A j *v x) * c"
  have "outer (A i *v x) (A j *v u) + outer (A i *v v) (A j *v x) = outer x (cnj (?k i) *s (A j *v u)) + outer (cnj (?k j) *s (A i *v v)) x"
    by (subst im[of i], subst im[of j]) (simp only: outer_scales complex_cnj_cnj)
  also have "\<dots> \<in> crossing x" by (rule crossingI) (simp_all add: cinner_scale_right o u v)
  finally show "outer (A i *v x) (A j *v u) + outer (A i *v v) (A j *v x) \<in> crossing x" .
qed

lemma image_of_x_end:
  assumes s: "splits A x" and r: "rigid A x" and p: "pure_image A x (c *s x)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
  by (rule crossing_invariant_end[OF s r fixed_line_crossing[OF s p]])

lemma image_in_x_end:
  assumes s: "splits A x" and r: "rigid A x" and p: "\<And>M v. M \<in> kraus_space A \<Longrightarrow> cinner x v = 0 \<Longrightarrow> \<exists>c. M *v v = c *s x"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
proof (rule crossing_invariant_end[OF s r crossing_invariant])
  note ch = splitsD(1)[OF s]
  fix i j u v assume u: "cinner x u = 0" and v: "cinner x v = 0"
  obtain w where w: "cinner w w = 1" "cinner x w = 0" using unit_in_plane[OF splitsD(4)[OF s]] by blast
  obtain N where N: "N \<in> kraus_space A" "N *v w \<noteq> 0" using no_common_kernel[OF ch, of w] w(1) by fastforce
  obtain c where c: "N *v w = c *s x" using p[OF N(1) w(2)] by blast
  have c0: "c \<noteq> 0" using N(2) c by auto
  have o: "cinner x (A j *v x) = 0" for j
  proof -
    have "cinner (A j *v x) (c *s x) = 0" using separatedD[OF splitsD(3)[OF s w(2)] kraus_in_space N(1)] unfolding c .
    hence "cinner (A j *v x) x = 0" using c0 by (simp add: cinner_scale_right)
    thus ?thesis by (rule cinner_zero_flip)
  qed
  obtain a where a: "A j *v u = a *s x" using p[OF kraus_in_space u] by blast
  obtain b where b: "A i *v v = b *s x" using p[OF kraus_in_space v] by blast
  have "outer (A i *v x) (A j *v u) + outer (A i *v v) (A j *v x) = outer x (cnj b *s (A j *v x)) + outer (cnj a *s (A i *v x)) x"
    unfolding a b outer_scales by (simp add: add.commute)
  also have "\<dots> \<in> crossing x" by (rule crossingI) (simp_all add: cinner_scale_right o)
  finally show "outer (A i *v x) (A j *v u) + outer (A i *v v) (A j *v x) \<in> crossing x" .
qed

lemma dim_one_functional:
  fixes S :: "(complex ^ 'd::finite ^ 'd) set"
  assumes S: "mspace.subspace S" and f: "\<And>M N. f (M + N) = f M + f N" "\<And>c M. f (mscale c M) = c * f M" and i: "\<And>W. W \<in> S \<Longrightarrow> f W = 0 \<Longrightarrow> W = 0"
  shows "\<exists>B. S \<subseteq> mspace.span {B}"
proof (cases "\<exists>B\<in>S. f B \<noteq> 0")
  case True
  then obtain B where B: "B \<in> S" "f B \<noteq> 0" by blast
  have "W \<in> mspace.span {B}" if W: "W \<in> S" for W
  proof -
    let ?N = "W + mscale (- (f W / f B)) B"
    have "?N \<in> S" by (intro mspace.subspace_add[OF S] mspace.subspace_scale[OF S] W B(1))
    moreover have "f ?N = 0" unfolding f using B(2) by simp
    ultimately have "?N = 0" by (rule i)
    hence "W = mscale (f W / f B) B" by (simp add: vec_eq_iff add_eq_0_iff2)
    thus ?thesis by (metis mspace.span_base mspace.span_scale singletonI)
  qed
  thus ?thesis by blast
next
  case False
  thus ?thesis using i mspace.span_zero by (intro exI[of _ 0]) blast
qed

lemma dim_two_functionals:
  fixes S :: "(complex ^ 'd::finite ^ 'd) set"
  assumes S: "mspace.subspace S" and f: "\<And>M N. f (M + N) = f M + f N" "\<And>c M. f (mscale c M) = c * f M"
    and g: "\<And>M N. g (M + N) = g M + g N" "\<And>c M. g (mscale c M) = c * g M"
    and i: "\<And>W. W \<in> S \<Longrightarrow> f W = 0 \<Longrightarrow> g W = 0 \<Longrightarrow> W = 0"
  shows "mspace.dim S \<le> 2"
proof -
  let ?K = "{W \<in> S. f W = 0}"
  have f0: "f 0 = 0" using f(2)[of 0 0] by (simp add: mspace.scale_zero_left)
  have "mspace.subspace ?K" using S by (auto simp: mspace.subspace_def f f0)
  from dim_one_functional[OF this g] i obtain B where B: "?K \<subseteq> mspace.span {B}" by blast
  have "\<exists>C. S \<subseteq> mspace.span {B, C}"
  proof (cases "\<exists>C\<in>S. f C \<noteq> 0")
    case True
    then obtain C where C: "C \<in> S" "f C \<noteq> 0" by blast
    have "W \<in> mspace.span {B, C}" if W: "W \<in> S" for W
    proof -
      let ?N = "W + mscale (- (f W / f C)) C"
      have "?N \<in> S" by (intro mspace.subspace_add[OF S] mspace.subspace_scale[OF S] W C(1))
      moreover have "f ?N = 0" unfolding f using C(2) by simp
      ultimately have "?N \<in> mspace.span {B}" using B by blast
      hence 1: "?N \<in> mspace.span {B, C}" using mspace.span_mono[of "{B}" "{B, C}"] by blast
      have 2: "mscale (f W / f C) C \<in> mspace.span {B, C}" by (intro mspace.span_scale mspace.span_base) simp
      have "W = ?N + mscale (f W / f C) C" by (simp add: vec_eq_iff)
      thus ?thesis using mspace.span_add[OF 1 2] by simp
    qed
    thus ?thesis by blast
  next
    case False
    hence "S \<subseteq> ?K" by blast
    thus ?thesis using B mspace.span_mono[of "{B}" "{B, 0}"] by blast
  qed
  then obtain C where "S \<subseteq> mspace.span {B, C}" by blast
  hence "mspace.dim S \<le> card {B, C}" by (intro mspace.dim_le_card) simp_all
  also have "\<dots> \<le> 2" by (simp add: card_insert_if)
  finally show ?thesis .
qed

lemma small_dimension_end:
  assumes ch: "channel A" and d: "2 \<le> mspace.dim (complement A 3)" "mspace.dim (complement A 2) \<le> 2"
  shows "complement A 3 = complement A 2"
  using d complement_decreasing[OF ch, of 2 3] by (intro mspace.subspace_dim_equal subspace_perp) simp_all

end

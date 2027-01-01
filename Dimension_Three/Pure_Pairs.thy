theory Pure_Pairs
  imports Irreducible_Commutant
begin

section \<open>Pure vectors of an irreducible system\<close>

text \<open>A channel on $M_3$ is active if $S_1$ is irreducible, $S_2\neq S_1$, and $S_2\neq M_3$.\<close>

definition active :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> bool" where
  "active A \<longleftrightarrow> channel A \<and> \<not> reducible A \<and> complement A 2 \<noteq> complement A 1 \<and> complement A 2 \<noteq> {0}"

lemma activeD: "active A \<Longrightarrow> channel A" "active A \<Longrightarrow> \<not> reducible A"
  by (simp_all add: active_def)

lemma orthogonal_part: "cinner a a = 1 \<Longrightarrow> cinner a (t *s (v - cinner a v *s a)) = 0" for a v :: "complex ^ 'd::finite"
  by (simp add: cinner_scale_right cinner_diff)

lemma proportional_images:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and uv: "u \<noteq> 0" "\<And>c. v \<noteq> c *s u"
    and l: "\<And>M N. l (M + N) = l M + l N" "\<And>c M. l (mscale c M) = c * l M"
    and im: "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v u = l M *s u'" "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v v = l M *s v'"
  shows False
proof -
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R u) (r *\<^sub>R u) = 1" using unit_multiple[OF uv(1)] by blast
  let ?a = "of_real r *s u"
  have a: "cinner ?a ?a = 1" using r(2) by (simp only: vec_scaleR)
  let ?k = "cinner ?a v"
  let ?w = "v - ?k *s ?a"
  have "?w \<noteq> 0" using uv(2)[of "?k * of_real r"] by (simp add: vec.scale_scale)
  then obtain t :: real where t: "t \<noteq> 0" "cinner (t *\<^sub>R ?w) (t *\<^sub>R ?w) = 1" using unit_multiple by blast
  let ?b = "of_real t *s ?w"
  have b: "cinner ?b ?b = 1" using t(2) by (simp only: vec_scaleR)
  have ab: "cinner ?a ?b = 0" by (rule orthogonal_part[OF a])
  have "reducible A \<or> complement A 2 = complement A 1 \<or> complement A 2 = {0}"
  proof (rule protected_plane[OF activeD(1)[OF act] a b ab l])
    fix M assume M: "M \<in> kraus_space A"
    show "M *v ?a = l M *s (of_real r *s u')" unfolding matrix_vector_linear im(1)[OF M] by (simp add: vec.scale_scale mult.commute)
    show "M *v ?b = l M *s (of_real t *s (v' - ?k *s (of_real r *s u')))" unfolding matrix_vector_linear im[OF M]
      by (simp add: vec_eq_iff algebra_simps)
  qed
  thus False using act unfolding active_def by blast
qed

lemma image_functional: "cinner u' ((M + N) *v u) = cinner u' (M *v u) + cinner u' (N *v u)" "cinner u' (mscale c M *v u) = c * cinner u' (M *v u)"
  for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right)

lemma pure_independent:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and p: "pure_image A u u'" "pure_image A v v'" and n: "\<And>c. v \<noteq> c *s u"
  shows "\<exists>M\<in>kraus_space A. M *v u = u' \<and> M *v v = 0"
proof -
  let ?f = "\<lambda>M. cinner u' (M *v u)" and ?g = "\<lambda>M. cinner v' (M *v v)"
  consider M where "M \<in> kraus_space A" "?f M = 1" "?g M = 0" | k where "\<forall>M\<in>kraus_space A. ?f M = k * ?g M"
    using functional_split[OF subspace_kraus_space, of ?f ?g A] image_functional by blast
  thus ?thesis
  proof cases
    case 1 thus ?thesis using pure_imageD(3)[OF p(1), of M] pure_imageD(3)[OF p(2), of M] by (intro bexI[of _ M]) simp_all
  next
    case 2
    have "False"
    proof (rule proportional_images[OF act pure_imageD(1)[OF p(1)] n, where l = ?g and u' = "k *s u'" and v' = v'])
      fix M assume M: "M \<in> kraus_space A"
      show "M *v u = ?g M *s (k *s u')" using pure_imageD(3)[OF p(1) M] 2 M by (simp add: vec.scale_scale mult.commute)
      show "M *v v = ?g M *s v'" by (rule pure_imageD(3)[OF p(2) M])
    qed (simp_all add: image_functional)
    thus ?thesis ..
  qed
qed

lemma quotient_scale: "x = b *s w \<Longrightarrow> y = a *s w \<Longrightarrow> a \<noteq> 0 \<Longrightarrow> x = (b / a) *s y" for x y w :: "complex ^ 'd::finite"
  by (simp add: vec_eq_iff)

lemma nonparallel_sym: "(\<And>c. v \<noteq> c *s u) \<Longrightarrow> u \<noteq> 0 \<Longrightarrow> u \<noteq> c *s v" for u v :: "complex ^ 'd::finite"
proof
  assume h: "\<And>c. v \<noteq> c *s u" and u: "u \<noteq> 0" and e: "u = c *s v"
  have "c \<noteq> 0" using u e by auto
  hence "v = (1 / c) *s u" using quotient_scale[of v 1 v u c] e by simp
  thus False using h by blast
qed

lemma orthogonal_nonparallel: "cinner u v = 0 \<Longrightarrow> v \<noteq> 0 \<Longrightarrow> v \<noteq> c *s u" for u v :: "complex ^ 'd::finite"
  by (metis cinner_self_norm cinner_scale_left mult_zero_right norm_eq_zero of_real_eq_0_iff power_eq_0_iff)

lemma pure_in_plane:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and p: "pure_image A x x'" "pure_image A y y'" and o: "cinner x' y' = 0" and v: "pure_image A (c *s x + d *s y) v'"
  shows "c = 0 \<or> d = 0"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  have yx: "y \<noteq> k *s x" for k
  proof
    assume y: "y = k *s x"
    obtain M where M: "M \<in> kraus_space A" "M *v y \<noteq> 0" using no_common_kernel[OF activeD(1)[OF act], of y] pure_imageD(1)[OF p(2)] by blast
    have 1: "M *v y = cinner y' (M *v y) *s y'" by (rule pure_imageD(3)[OF p(2) M(1)])
    have 2: "M *v y = (k * cinner x' (M *v x)) *s x'" using pure_imageD(3)[OF p(1) M(1)] unfolding y matrix_vector_linear by (metis vec.scale_scale)
    have "cinner (M *v y) (M *v y) = 0" by (subst (1) 2, subst 1) (simp add: cinner_scale_left cinner_scale_right o)
    thus False using M(2) by (simp add: cinner_self_norm)
  qed
  obtain M where M: "M \<in> kraus_space A" "M *v x = x'" "M *v y = 0" using pure_independent[OF act p yx] by blast
  obtain N where N: "N \<in> kraus_space A" "N *v y = y'" "N *v x = 0"
    using pure_independent[OF act p(2,1) nonparallel_sym[OF yx pure_imageD(1)[OF p(1)]]] by blast
  have "c *s x' = cinner v' (c *s x') *s v'" using pure_imageD(3)[OF v M(1)] by (simp add: matrix_vector_linear M)
  moreover have "d *s y' = cinner v' (d *s y') *s v'" using pure_imageD(3)[OF v N(1)] by (simp add: matrix_vector_linear N)
  ultimately have "cinner (c *s x') (d *s y') = cnj (cinner v' (c *s x')) * cinner v' (d *s y')"
    using pure_imageD(2)[OF v] by (metis cinner_scale_left cinner_scale_right mult.right_neutral mult.assoc)
  hence "cinner v' (c *s x') = 0 \<or> cinner v' (d *s y') = 0" using o by (simp add: cinner_scale_left cinner_scale_right)
  hence "c *s x' = 0 \<or> d *s y' = 0" using \<open>c *s x' = _\<close> \<open>d *s y' = _\<close> by (metis vec.scale_zero_left)
  thus False using n pure_imageD(2)[OF p(1)] pure_imageD(2)[OF p(2)] by auto
qed

lemma line_or_two:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and u: "u \<noteq> 0"
  shows "(\<exists>u'. pure_image A u u') \<or> (\<exists>M\<in>kraus_space A. \<exists>N\<in>kraus_space A. M *v u \<noteq> 0 \<and> (\<forall>c. N *v u \<noteq> c *s (M *v u)))"
proof -
  obtain M where M: "M \<in> kraus_space A" "M *v u \<noteq> 0" using no_common_kernel[OF ch, of u] u by blast
  show ?thesis
  proof (cases "\<forall>N\<in>kraus_space A. \<exists>c. N *v u = c *s (M *v u)")
    case True thus ?thesis using pure_imageI[OF u M(2), of A] by blast
  qed (use M in blast)
qed

lemma common_perp:
  fixes n m :: "complex ^ 3"
  assumes n: "n \<noteq> 0" and m: "\<And>c. m \<noteq> c *s n"
  shows "\<exists>w. cinner w w = 1 \<and> cinner n w = 0 \<and> cinner m w = 0 \<and> (\<forall>v. cinner n v = 0 \<and> cinner m v = 0 \<longrightarrow> v = cinner w v *s w)"
proof -
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R n) (r *\<^sub>R n) = 1" using unit_multiple[OF n] by blast
  let ?a = "of_real r *s n"
  have a: "cinner ?a ?a = 1" using r(2) by (simp only: vec_scaleR)
  let ?k = "cinner ?a m"
  let ?w = "m - ?k *s ?a"
  have "?w \<noteq> 0" using m[of "?k * of_real r"] by (simp add: vec.scale_scale)
  then obtain t :: real where t: "t \<noteq> 0" "cinner (t *\<^sub>R ?w) (t *\<^sub>R ?w) = 1" using unit_multiple by blast
  let ?b = "of_real t *s ?w"
  have b: "cinner ?b ?b = 1" using t(2) by (simp only: vec_scaleR)
  have ab: "cinner ?a ?b = 0" by (rule orthogonal_part[OF a])
  obtain w where w: "cinner w w = 1" "cinner ?a w = 0" "cinner ?b w = 0" "\<And>v. v = cinner ?a v *s ?a + cinner ?b v *s ?b + cinner w v *s w"
    using third_vector[OF a b ab] by blast
  have nw: "cinner n w = 0" using w(2) r(1) by (simp add: cinner_scale_left)
  have mw: "cinner m w = 0" using w(3) t(1) nw by (simp add: cinner_scale_left cinner_diff)
  have "v = cinner w v *s w" if v: "cinner n v = 0" "cinner m v = 0" for v
  proof -
    have "cinner ?a v = 0" "cinner ?b v = 0" using v by (simp_all add: cinner_scale_left cinner_diff)
    thus ?thesis using w(4)[of v] by simp
  qed
  thus ?thesis using w(1) nw mw by blast
qed

lemma parallel_normals:
  fixes n m :: "complex ^ 'd::finite"
  assumes n: "n \<noteq> 0" and h: "\<And>v. cinner n v = 0 \<Longrightarrow> cinner m v = 0"
  shows "\<exists>c. m = c *s n"
proof -
  let ?k = "cinner n m / cinner n n" and ?nn = "cinner n n"
  have nn: "?nn \<noteq> 0" using n by (simp add: cinner_self_norm)
  let ?v = "m - ?k *s n"
  have 1: "cinner n ?v = 0" using nn by (simp add: cinner_diff cinner_scale_right)
  have "cinner ?v ?v = cinner m ?v - cnj ?k * cinner n ?v" by (simp only: cinner_diff(1) cinner_scale_left)
  hence "cinner ?v ?v = 0" using 1 h[OF 1] by simp
  hence "?v = 0" by (simp only: cinner_self_norm of_real_eq_0_iff power_eq_0_iff norm_eq_zero)
  thus ?thesis by (intro exI[of _ ?k]) simp
qed

lemma separated_one_pure:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and s: "separated A u v" and u: "u \<noteq> 0" and v: "v \<noteq> 0"
  shows "(\<exists>u'. pure_image A u u') \<or> (\<exists>v'. pure_image A v v')"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  obtain M1 M2 where M: "M1 \<in> kraus_space A" "M2 \<in> kraus_space A" "M1 *v u \<noteq> 0" "\<And>c. M2 *v u \<noteq> c *s (M1 *v u)" using line_or_two[OF ch u] n by blast
  obtain N1 N2 where N: "N1 \<in> kraus_space A" "N2 \<in> kraus_space A" "N1 *v v \<noteq> 0" "\<And>c. N2 *v v \<noteq> c *s (N1 *v v)" using line_or_two[OF ch v] n by blast
  obtain w where w: "cinner w w = 1" "\<And>x. cinner (M1 *v u) x = 0 \<Longrightarrow> cinner (M2 *v u) x = 0 \<Longrightarrow> x = cinner w x *s w" using common_perp[OF M(3,4)] by blast
  have e: "N1 *v v = cinner w (N1 *v v) *s w" "N2 *v v = cinner w (N2 *v v) *s w"
    by (rule w(2); rule separatedD[OF s]; rule M N)+
  hence z: "cinner w (N1 *v v) \<noteq> 0" using N(3) by (metis vec.scale_zero_left)
  have "N2 *v v = (cinner w (N2 *v v) / cinner w (N1 *v v)) *s (N1 *v v)" by (rule quotient_scale[OF e(2) e(1) z])
  thus False using N(4) by blast
qed

end

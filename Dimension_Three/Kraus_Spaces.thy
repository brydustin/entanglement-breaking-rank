theory Kraus_Spaces
  imports "Entanglement_Breaking_Rank.Projection_Orbits"
begin

section \<open>Vectors with orthogonal images\<close>

text \<open>$\mathcal K$ is the span of the Kraus operators, and $N_k=S_k^\perp$. Two vectors $u,v$ are separated if $\mathcal Ku\perp\mathcal Kv$.
This means $uv^*\in N_1$.\<close>

definition kraus_space :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "kraus_space A = mspace.span (range A)"

abbreviation complement :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> nat \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "complement A k \<equiv> perp (power_system A k)"

definition separated :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> bool" where
  "separated A u v \<longleftrightarrow> (\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. cinner (M *v u) (N *v v) = 0)"

lemma subspace_kraus_space: "mspace.subspace (kraus_space A)"
  unfolding kraus_space_def by (rule mspace.subspace_span)

lemma kraus_in_space: "A i \<in> kraus_space A"
  unfolding kraus_space_def by (rule mspace.span_base) simp

lemmas kraus_space_add = mspace.subspace_add[OF subspace_kraus_space]
lemmas kraus_space_scale = mspace.subspace_scale[OF subspace_kraus_space]
lemmas kraus_space_diff = mspace.subspace_diff[OF subspace_kraus_space]

lemma matrix_vector_linear: "(M + N) *v u = M *v u + N *v u" "mscale c M *v u = c *s (M *v u)" "(M - N) *v u = M *v u - N *v u"
  "M *v (u + v) = M *v u + M *v v" "M *v (c *s u) = c *s (M *v u)" "M *v (u - v) = M *v u - M *v v"
  for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_vector_mult_def vec_eq_iff sum_distrib_left sum.distrib sum_subtractf algebra_simps)

lemma cinner_diff: "cinner (a - b) c = cinner a c - cinner b c" "cinner c (a - b) = cinner c a - cinner c b" for a b c :: "complex ^ 'd::finite"
  by (simp_all add: cinner_def algebra_simps sum_subtractf)

lemma kraus_space_induct [consumes 1, case_names zero step]:
  assumes "M \<in> kraus_space A" and "P 0" and "\<And>c i N. P N \<Longrightarrow> P (mscale c (A i) + N)"
  shows "P M"
  using assms(1) unfolding kraus_space_def
  by (induction rule: mspace.span_induct_alt) (use assms(2,3) in blast)+

lemma no_common_kernel:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and z: "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v u = 0"
  shows "u = 0"
proof -
  have "cinner u u = (\<Sum>i\<in>UNIV. cinner (A i *v u) (A i *v u))" by (rule channel_columns[OF ch, symmetric])
  also have "\<dots> = 0" using z[OF kraus_in_space] by simp
  finally show ?thesis by (simp add: cinner_self_norm)
qed

lemma equal_on_kraus_space:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and z: "\<And>i. A i *v u = A i *v v"
  shows "u = v"
proof -
  have "M *v (u - v) = 0" if "M \<in> kraus_space A" for M
    using that by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear z)
  from no_common_kernel[OF ch this] show ?thesis by simp
qed

lemma kraus_space_image:
  assumes "W \<in> complement A (Suc k)" and "M \<in> kraus_space A" and "N \<in> kraus_space A"
  shows "M ** W ** adj N \<in> complement A k"
proof -
  note S = subspace_perp[of "power_system A k"]
  have 1: "M ** W ** adj (A j) \<in> complement A k" if "M \<in> kraus_space A" for M j
    using that
  proof (induction rule: kraus_space_induct)
    case zero show ?case using mspace.subspace_0[OF S] by simp
  next
    case (step c i N)
    have "A i ** W ** adj (A j) \<in> complement A k" using assms(1) unfolding perp_power_system_Suc by blast
    thus ?case using step by (simp add: mult_add mult_mscale mspace.subspace_add[OF S] mspace.subspace_scale[OF S])
  qed
  show ?thesis using assms(3)
  proof (induction rule: kraus_space_induct)
    case zero show ?case using mspace.subspace_0[OF S] by (simp add: adj_def zero_vec_def[symmetric] vec_eq_iff matrix_matrix_mult_def)
  next
    case (step c i N)
    show ?case using step 1[OF assms(2), of i]
      by (simp add: adj_add mult_add mult_mscale mspace.subspace_add[OF S] mspace.subspace_scale[OF S])
  qed
qed

lemma complement_trace: "W \<in> complement A 0 \<longleftrightarrow> trace W = 0"
  unfolding power_system.simps perp_span by (simp add: perp_def hs_one)

lemma complement_decreasing: "channel A \<Longrightarrow> k \<le> l \<Longrightarrow> complement A l \<subseteq> complement A k"
  using power_system_mono[of A k l] by (auto simp: perp_def)

lemma complement_traceless: "channel A \<Longrightarrow> W \<in> complement A k \<Longrightarrow> trace W = 0"
  using complement_decreasing[of A 0 k] complement_trace[of W A] by auto

lemma first_complement:
  "W \<in> complement A 1 \<longleftrightarrow> (\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. trace (M ** W ** adj N) = 0)"
proof
  assume "W \<in> complement A 1"
  thus "\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. trace (M ** W ** adj N) = 0"
    using kraus_space_image[of W A 0] complement_trace by (metis One_nat_def)
next
  assume "\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. trace (M ** W ** adj N) = 0"
  hence "\<forall>i j. A i ** W ** adj (A j) \<in> complement A 0" using kraus_in_space complement_trace by blast
  thus "W \<in> complement A 1" using perp_power_system_Suc[of W A 0] by simp
qed

lemma outer_adj: "outer u v ** adj N = outer u (N *v v)" for N :: "complex ^ 'd::finite ^ 'd"
  using arg_cong[OF matrix_outer[of N v u], of adj] by (simp add: adj_mult adj_outer)

lemma sandwich_outer: "M ** outer u v ** adj N = outer (M *v u) (N *v v)" for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp add: matrix_outer outer_adj)

lemma separated_iff: "outer u v \<in> complement A 1 \<longleftrightarrow> separated A u v"
  unfolding first_complement sandwich_outer trace_outer separated_def using cinner_zero_flip by blast

lemma separatedD: "separated A u v \<Longrightarrow> M \<in> kraus_space A \<Longrightarrow> N \<in> kraus_space A \<Longrightarrow> cinner (M *v u) (N *v v) = 0"
  by (simp add: separated_def)

lemma separated_sym: "separated A u v \<Longrightarrow> separated A v u"
  unfolding separated_def using cinner_zero_flip by blast

lemma separated_combination: "separated A u v \<Longrightarrow> separated A u w \<Longrightarrow> separated A u (a *s v + b *s w)"
  by (simp add: separated_def matrix_vector_linear cinner_plus cinner_scale_right)

lemma separated_orthogonal: "channel A \<Longrightarrow> separated A u v \<Longrightarrow> cinner u v = 0"
  using channel_columns[of A u v] separatedD[OF _ kraus_in_space kraus_in_space, of A u v] by simp

lemma separated_self: "channel A \<Longrightarrow> separated A u u \<Longrightarrow> u = 0"
  using separated_orthogonal[of A u u] by (simp add: cinner_self_norm)

lemma separated_scale: "separated A (a *s u) (b *s v) \<longleftrightarrow> separated A u v" if "a \<noteq> 0" "b \<noteq> 0"
  using that by (simp add: separated_def matrix_vector_linear cinner_scale_left cinner_scale_right)

lemma functional_split:
  fixes f g :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex"
  assumes K: "mspace.subspace K" and f: "\<And>M N. f (M + N) = f M + f N" "\<And>c M. f (mscale c M) = c * f M"
    and g: "\<And>M N. g (M + N) = g M + g N" "\<And>c M. g (mscale c M) = c * g M"
  shows "(\<exists>M\<in>K. f M = 1 \<and> g M = 0) \<or> (\<exists>k. \<forall>M\<in>K. f M = k * g M)"
proof (cases "\<exists>M\<in>K. g M = 0 \<and> f M \<noteq> 0")
  case True
  then obtain M where "M \<in> K" "g M = 0" "f M \<noteq> 0" by blast
  thus ?thesis using mspace.subspace_scale[OF K, of M "1 / f M"] f(2) g(2) by (intro disjI1 bexI[of _ "mscale (1 / f M) M"]) simp_all
next
  case False
  show ?thesis
  proof (cases "\<exists>M\<in>K. g M \<noteq> 0")
    case True
    then obtain M0 where M0: "M0 \<in> K" "g M0 \<noteq> 0" by blast
    have "f M = (f M0 / g M0) * g M" if M: "M \<in> K" for M
    proof -
      let ?N = "M + mscale (- (g M / g M0)) M0"
      have "?N \<in> K" by (intro mspace.subspace_add[OF K] mspace.subspace_scale[OF K] M M0(1))
      moreover have "g ?N = 0" unfolding g using M0(2) by simp
      ultimately have "f ?N = 0" using False by blast
      thus ?thesis unfolding f using M0(2) by (simp add: field_simps)
    qed
    thus ?thesis by blast
  next
    case no: False
    hence "\<forall>M\<in>K. f M = 0 * g M" using False by auto
    thus ?thesis by blast
  qed
qed

section \<open>Pure vectors\<close>

text \<open>$u$ is pure with unit image $u'$ if $Mu\in\mathbb Cu'$ for all $M\in\mathcal K$.\<close>

definition pure_image :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> bool" where
  "pure_image A u u' \<longleftrightarrow> u \<noteq> 0 \<and> cinner u' u' = 1 \<and> (\<forall>M\<in>kraus_space A. M *v u = cinner u' (M *v u) *s u')"

lemma pure_imageD:
  assumes "pure_image A u u'"
  shows "u \<noteq> 0" "cinner u' u' = 1" "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v u = cinner u' (M *v u) *s u'"
  using assms unfolding pure_image_def by blast+

lemma pure_imageI:
  assumes u: "u \<noteq> 0" and w: "w \<noteq> 0" and m: "\<And>M. M \<in> kraus_space A \<Longrightarrow> \<exists>c. M *v u = c *s w"
  shows "\<exists>u' r. pure_image A u u' \<and> r \<noteq> 0 \<and> u' = r *s w"
proof -
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R w) (r *\<^sub>R w) = 1" using unit_multiple[OF w] by blast
  let ?w = "r *\<^sub>R w"
  have "M *v u = cinner ?w (M *v u) *s ?w" if M: "M \<in> kraus_space A" for M
  proof -
    obtain c where "M *v u = c *s w" using m[OF M] by blast
    hence c: "M *v u = (c / of_real r) *s ?w" using r(1) by (simp add: vec_scaleR vec_eq_iff)
    show ?thesis unfolding c cinner_scale_right r(2) by simp
  qed
  thus ?thesis using u r unfolding pure_image_def by (intro exI[of _ ?w] exI[of _ "of_real r"]) (auto simp: vec_scaleR)
qed

lemma pure_active:
  assumes ch: "channel A" and p: "pure_image A u u'"
  shows "\<exists>M\<in>kraus_space A. cinner u' (M *v u) = 1"
proof -
  obtain M where M: "M \<in> kraus_space A" "M *v u \<noteq> 0" using no_common_kernel[OF ch, of u] pure_imageD(1)[OF p] by blast
  hence c: "cinner u' (M *v u) \<noteq> 0" using pure_imageD(3)[OF p M(1)] by (metis vec.scale_zero_left)
  show ?thesis using c by (intro bexI[of _ "mscale (1 / cinner u' (M *v u)) M"] kraus_space_scale M(1)) (simp add: matrix_vector_linear cinner_scale_right)
qed

lemma pure_scale: "pure_image A u u' \<Longrightarrow> c \<noteq> 0 \<Longrightarrow> pure_image A (c *s u) u'"
  by (auto simp: pure_image_def matrix_vector_linear cinner_scale_right vec_eq_iff)

lemma separated_images:
  assumes ch: "channel A" and p: "pure_image A u u'"
  shows "separated A u v \<longleftrightarrow> (\<forall>N\<in>kraus_space A. cinner u' (N *v v) = 0)"
proof
  assume s: "separated A u v"
  obtain M where M: "M \<in> kraus_space A" "cinner u' (M *v u) = 1" using pure_active[OF ch p] by blast
  hence "M *v u = u'" using pure_imageD(3)[OF p M(1)] by simp
  thus "\<forall>N\<in>kraus_space A. cinner u' (N *v v) = 0" using separatedD[OF s M(1)] by simp
next
  assume h: "\<forall>N\<in>kraus_space A. cinner u' (N *v v) = 0"
  show "separated A u v" unfolding separated_def
  proof (intro ballI)
    fix M N assume "M \<in> kraus_space A" "N \<in> kraus_space A"
    thus "cinner (M *v u) (N *v v) = 0" using h pure_imageD(3)[OF p, of M] by (metis cinner_scale_left mult_zero_right)
  qed
qed

lemma both_pure_separated:
  assumes ch: "channel A" and p: "pure_image A u u'" "pure_image A v v'"
  shows "separated A u v \<longleftrightarrow> cinner u' v' = 0"
proof
  obtain N where N: "N \<in> kraus_space A" "cinner v' (N *v v) = 1" using pure_active[OF ch p(2)] by blast
  hence "N *v v = v'" using pure_imageD(3)[OF p(2) N(1)] by simp
  thus "separated A u v \<Longrightarrow> cinner u' v' = 0" unfolding separated_images[OF ch p(1)] using N(1) by metis
  show "separated A u v" if "cinner u' v' = 0"
    unfolding separated_images[OF ch p(1)] using that pure_imageD(3)[OF p(2)] by (metis cinner_scale_right mult_zero_right)
qed

end

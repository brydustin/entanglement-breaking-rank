theory Joint_Eigenbasis
  imports "HOL-Analysis.Analysis"
begin

section \<open>Common eigenvectors of two commuting symmetric maps\<close>

lemma symmetric_eigenvector:
  fixes f :: "'a::euclidean_space \<Rightarrow> 'a"
  assumes S: "subspace S" and ne: "\<exists>v\<in>S. v \<noteq> 0" and f: "linear f" and inv: "\<And>v. v \<in> S \<Longrightarrow> f v \<in> S"
    and sym: "\<And>v w. v \<in> S \<Longrightarrow> w \<in> S \<Longrightarrow> v \<bullet> f w = f v \<bullet> w"
  shows "\<exists>v\<in>S. \<exists>c. v \<noteq> 0 \<and> f v = c *\<^sub>R v"
proof -
  let ?K = "S \<inter> sphere 0 1"
  have cK: "compact ?K" using closed_subspace[OF S] by (simp add: closed_Int_compact)
  obtain v0 where v0: "v0 \<in> S" "v0 \<noteq> 0" using ne by blast
  have "(1 / norm v0) *\<^sub>R v0 \<in> ?K" using v0 by (simp add: subspace_scale[OF S])
  hence K0: "?K \<noteq> {}" by blast
  have co: "continuous_on ?K (\<lambda>v. v \<bullet> f v)" using linear_continuous_on[OF f[unfolded linear_conv_bounded_linear]] by (intro continuous_intros)
  obtain v where v: "v \<in> ?K" and mx: "\<And>w. w \<in> ?K \<Longrightarrow> w \<bullet> f w \<le> v \<bullet> f v" using continuous_attains_sup[OF cK K0 co] by blast
  define m where "m = v \<bullet> f v"
  have vS: "v \<in> S" and vv: "v \<bullet> v = 1" using v by (simp_all add: norm_eq_1)
  have le: "w \<bullet> f w \<le> m * (w \<bullet> w)" if w: "w \<in> S" for w
  proof (cases "w = 0")
    case False
    let ?u = "(1 / norm w) *\<^sub>R w"
    have "?u \<in> ?K" using w False by (simp add: subspace_scale[OF S])
    hence "?u \<bullet> f ?u \<le> m" unfolding m_def by (rule mx)
    hence "(w \<bullet> f w) / (norm w)\<^sup>2 \<le> m" by (simp add: linear_scale[OF f] power2_eq_square)
    thus ?thesis using False by (simp add: divide_le_eq power2_norm_eq_inner)
  qed (simp add: linear_0[OF f])
  have orth: "w \<bullet> (f v - m *\<^sub>R v) = 0" if w: "w \<in> S" for w
  proof (rule ccontr)
    let ?b = "w \<bullet> (f v - m *\<^sub>R v)" and ?g = "m * (w \<bullet> w) - w \<bullet> f w"
    assume b: "?b \<noteq> 0"
    have q: "0 \<le> - 2 * s * ?b + s\<^sup>2 * ?g" for s
    proof -
      have sw: "v + s *\<^sub>R w \<in> S" using vS w by (simp add: subspace_add[OF S] subspace_scale[OF S])
      have "v \<bullet> f w = w \<bullet> f v" using sym[OF vS w] by (simp add: inner_commute)
      hence "m * ((v + s *\<^sub>R w) \<bullet> (v + s *\<^sub>R w)) - (v + s *\<^sub>R w) \<bullet> f (v + s *\<^sub>R w) = - 2 * s * ?b + s\<^sup>2 * ?g"
        using vv m_def by (simp add: linear_add[OF f] linear_scale[OF f] inner_simps inner_commute[of v w] power2_eq_square algebra_simps)
      thus ?thesis using le[OF sw] by linarith
    qed
    have g0: "0 \<le> ?g" using le[OF w] by simp
    define s where "s = ?b / (?g + 1)"
    have "- 2 * (B / (G + 1)) * B + (B / (G + 1))\<^sup>2 * G < 0" if "B \<noteq> 0" "0 \<le> G" for B G :: real
    proof -
      define r where "r = B / (G + 1)"
      have B: "B = r * (G + 1)" and r0: "r \<noteq> 0" using that by (simp_all add: r_def)
      have "- 2 * r * B + r\<^sup>2 * G = - (r\<^sup>2 * (G + 2))" unfolding B by (simp add: power2_eq_square algebra_simps)
      moreover have "r\<^sup>2 * (G + 2) > 0" using r0 that(2) by (intro mult_pos_pos) auto
      ultimately show ?thesis unfolding r_def[symmetric] by linarith
    qed
    from this[OF b g0] show False using q[of s] unfolding s_def by linarith
  qed
  have "f v - m *\<^sub>R v \<in> S" using inv[OF vS] vS by (simp add: subspace_diff[OF S] subspace_scale[OF S])
  hence "f v - m *\<^sub>R v = 0" using orth by (metis inner_eq_zero_iff)
  moreover have "v \<noteq> 0" using vv by auto
  ultimately show ?thesis using vS by (intro bexI[of _ v] exI[of _ m]) auto
qed

theorem joint_eigenbasis:
  fixes f g :: "'a::euclidean_space \<Rightarrow> 'a"
  assumes f: "linear f" and g: "linear g"
  shows "subspace S \<Longrightarrow> (\<And>v. v \<in> S \<Longrightarrow> f v \<in> S) \<Longrightarrow> (\<And>v. v \<in> S \<Longrightarrow> g v \<in> S) \<Longrightarrow>
     (\<And>v w. v \<in> S \<Longrightarrow> w \<in> S \<Longrightarrow> v \<bullet> f w = f v \<bullet> w) \<Longrightarrow> (\<And>v w. v \<in> S \<Longrightarrow> w \<in> S \<Longrightarrow> v \<bullet> g w = g v \<bullet> w) \<Longrightarrow>
     (\<And>v. v \<in> S \<Longrightarrow> f (g v) = g (f v)) \<Longrightarrow>
     \<exists>B. finite B \<and> B \<subseteq> S \<and> span B = S \<and> pairwise orthogonal B \<and> (\<forall>v\<in>B. norm v = 1 \<and> (\<exists>\<alpha> \<beta>. f v = \<alpha> *\<^sub>R v \<and> g v = \<beta> *\<^sub>R v))"
proof (induct "dim S" arbitrary: S rule: less_induct)
  case less
  note S = less(2) and fS = less(3) and gS = less(4) and fs = less(5) and gs = less(6) and fg = less(7)
  show ?case
  proof (cases "\<exists>v\<in>S. v \<noteq> 0")
    case False
    hence "S = {0}" using subspace_0[OF S] by blast
    thus ?thesis by (intro exI[of _ "{}"]) simp
  next
    case True
    obtain u c where u: "u \<in> S" "u \<noteq> 0" "f u = c *\<^sub>R u" using symmetric_eigenvector[OF S True f fS fs] by blast
    let ?E = "{v \<in> S. f v = c *\<^sub>R v}"
    have E: "subspace ?E"
      using S unfolding subspace_def by (simp add: linear_0[OF f] linear_add[OF f] linear_scale[OF f] scaleR_add_right)
    have gE: "g v \<in> ?E" if "v \<in> ?E" for v using that gS fg[of v] by (simp add: linear_scale[OF g])
    obtain w e where w: "w \<in> ?E" "w \<noteq> 0" "g w = e *\<^sub>R w"
      using symmetric_eigenvector[OF E _ g gE] u gs by blast
    define v where "v = (1 / norm w) *\<^sub>R w"
    have vS: "v \<in> S" and v1: "norm v = 1" and fv: "f v = c *\<^sub>R v" and gv: "g v = e *\<^sub>R v"
      using w by (simp_all add: v_def subspace_scale[OF S] linear_scale[OF f] linear_scale[OF g])
    let ?T = "{w \<in> S. w \<bullet> v = 0}"
    have T: "subspace ?T" using S unfolding subspace_def by (simp add: inner_add_left)
    have ef: "f w \<in> ?T" and eg: "g w \<in> ?T" if "w \<in> ?T" for w
      using that fS[of w] gS[of w] fs[of w v] gs[of w v] vS by (simp_all add: fv gv)
    have "v \<notin> ?T" using v1 by (simp add: norm_eq_1)
    hence "?T \<subset> S" using vS by blast
    hence "dim ?T < dim S" using S T by (metis dim_psubset span_eq_iff)
    from less(1)[OF this T ef eg] fs gs fg
    obtain B where B: "finite B" "B \<subseteq> ?T" "span B = ?T" "pairwise orthogonal B" and Bv: "\<forall>v\<in>B. norm v = 1 \<and> (\<exists>\<alpha> \<beta>. f v = \<alpha> *\<^sub>R v \<and> g v = \<beta> *\<^sub>R v)"
      by (smt (verit, best) mem_Collect_eq)
    have sp: "span (insert v B) = S"
    proof
      show "span (insert v B) \<subseteq> S" by (rule span_minimal) (use vS B(2) S in auto)
      show "S \<subseteq> span (insert v B)"
      proof
        fix w assume w: "w \<in> S"
        have "w - (w \<bullet> v) *\<^sub>R v \<in> ?T" using w vS v1 S by (simp add: subspace_diff subspace_scale inner_diff_left norm_eq_1)
        thus "w \<in> span (insert v B)" unfolding B(3)[symmetric] span_insert by blast
      qed
    qed
    have "pairwise orthogonal (insert v B)" using B(2,4) by (auto simp: pairwise_insert orthogonal_def inner_commute)
    thus ?thesis using B(1,2) Bv sp vS v1 fv gv by (intro exI[of _ "insert v B"]) blast
  qed
qed

end

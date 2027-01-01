theory Finite_Test
  imports Powers_Of_Channels Limit_At_One
begin

section \<open>A finite test for all powers\<close>

declare power_system.simps(2) [simp del]

lemma cinner_adj_left: "cinner (adj W *v a) b = cinner a (W *v b)" for W :: "complex ^ 'd::finite ^ 'd"
proof -
  have "cinner (adj W *v a) b = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (a $ j) * (W $ j $ i * b $ i))"
    by (simp add: cinner_def adj_def matrix_vector_mult_def sum_distrib_left sum_distrib_right mult_ac)
  also have "\<dots> = cinner a (W *v b)" unfolding cinner_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left by (rule sum.swap)
  finally show ?thesis .
qed

lemma trace_outer: "trace (outer u v) = cinner v u"
  by (simp add: trace_def outer_def cinner_def mult.commute)

lemma hs_outer_general: "hs A (outer u v) = cinner (A *v v) u" for A :: "complex ^ 'd::finite ^ 'd"
  by (simp add: hs_def outer_def cinner_def matrix_vector_mult_def sum_distrib_left sum_distrib_right mult_ac)

text \<open>A matrix of rank one with trace zero is not a multiple of a Hermitian matrix.\<close>

lemma traceless_rank_one:
  fixes Z :: "complex ^ 'd::finite ^ 'd"
  assumes Z: "Z = outer u v" and "trace Z = 0" and a: "adj Z = mscale c Z"
  shows "Z = 0"
proof -
  have "Z ** Z = 0" using assms(2) unfolding Z outer_mult_outer trace_outer by (simp add: vec_eq_iff)
  hence "adj Z ** Z = 0" unfolding a mult_mscale by (simp add: vec_eq_iff)
  thus ?thesis by (rule adj_mult_self_zero)
qed

lemma perp_words:
  "W \<in> perp (power_system A (k + n)) \<Longrightarrow> v \<in> words n \<Longrightarrow> w \<in> words n \<Longrightarrow> word A v ** W ** adj (word A w) \<in> perp (power_system A k)"
proof (induction n arbitrary: v w W)
  case (Suc n)
  obtain i v' j w' where s: "v = i # v'" "v' \<in> words n" "w = j # w'" "w' \<in> words n" using Suc.prems(2,3) by (auto simp: words_def length_Suc_conv)
  have "A i ** W ** adj (A j) \<in> perp (power_system A (k + n))"
    using Suc.prems(1) unfolding add_Suc_right perp_power_system_Suc by blast
  from Suc.IH[OF this s(2,4)] show ?case unfolding s word.simps by (simp add: adj_mult matrix_mul_assoc)
qed simp

lemma codimension_one_step:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and dim: "mspace.dim (power_system A k) = CARD('d) * CARD('d) - 1"
  shows "power_system A (Suc k) = UNIV"
proof (rule ccontr)
  assume ne: "power_system A (Suc k) \<noteq> UNIV"
  let ?N = "perp (power_system A k)"
  have "mspace.dim ?N = 1" proof -
    have "CARD('d) * CARD('d) \<ge> 1" by (simp add: Suc_le_eq)
    thus ?thesis using dim_perp[OF subspace_power_system[of A k]] dim by linarith
  qed
  then obtain B where B: "B \<subseteq> ?N" "?N \<subseteq> mspace.span B" "card B = 1" using mspace.basis_exists[of ?N] by metis
  then obtain Z where Z: "B = {Z}" using card_1_singletonE by metis
  have N: "\<exists>c. W = mscale c Z" if "W \<in> ?N" for W using B(2) that unfolding Z mspace.span_singleton by blast
  have ZN: "Z \<in> ?N" using B(1) Z by simp
  have "perp (power_system A (Suc k)) \<noteq> {0}"
  proof
    assume "perp (power_system A (Suc k)) = {0}"
    hence "perp (perp (power_system A (Suc k))) = UNIV" by (simp add: perp_def)
    thus False using ne perp_perp[OF subspace_power_system[of A "Suc k"]] by simp
  qed
  then obtain W where W: "W \<in> perp (power_system A (Suc k))" "W \<noteq> 0" using mspace.subspace_0[OF subspace_perp] by blast
  have le: "power_system A k \<subseteq> power_system A (Suc k)" by (rule power_system_Suc[OF ch])
  hence "W \<in> ?N" using W(1) unfolding perp_def by blast
  then obtain c where c: "W = mscale c Z" using N by blast
  hence c0: "c \<noteq> 0" and Z0: "Z \<noteq> 0" using W(2) by (auto simp: vec_eq_iff)
  have "mscale (1 / c) W \<in> perp (power_system A (Suc k))" by (rule mspace.subspace_scale[OF subspace_perp W(1)])
  moreover have "mscale (1 / c) W = Z" using c0 by (simp add: c vec_eq_iff)
  ultimately have "Z \<in> perp (power_system A (Suc k))" by simp
  hence "?N \<subseteq> perp (power_system A (Suc k))" using N mspace.subspace_scale[OF subspace_perp] by blast
  hence "power_system A (Suc k) \<subseteq> power_system A k" by (simp only: perp_antimono_iff[OF subspace_power_system subspace_power_system])
  hence "power_system A k = power_system A (Suc k)" using le by blast
  hence Zk: "Z \<in> perp (power_system A (k + k))" using ZN by (simp only: power_system_constant)
  have tr: "trace Z = 0" using ZN one_in_power_system[OF ch, of k] unfolding hs_one[symmetric] perp_def by blast
  have "adj Z \<in> ?N"
    unfolding perp_def
  proof (intro CollectI ballI)
    fix X assume "X \<in> power_system A k"
    hence "hs (adj X) Z = 0" using ZN power_system_adj unfolding perp_def by blast
    hence "hs Z (adj X) = 0" using hs_commute[of Z "adj X"] by simp
    moreover have "hs X (adj Z) = hs Z (adj X)" unfolding trace_mult_hs[symmetric, of "adj X" "adj Z"] adj_adj
      using trace_mult_hs[of "adj X" "adj Z"] trace_mult_hs[of "adj Z" "adj X"] trace_cyclic[of "adj X" "adj Z"] by simp
    ultimately show "hs X (adj Z) = 0" by simp
  qed
  then obtain a where a: "adj Z = mscale a Z" using N by blast
  have "\<forall>v\<in>words k. \<forall>w\<in>words k. \<exists>c. word A v ** Z ** adj (word A w) = mscale c Z" using perp_words[OF Zk] N by blast
  then obtain c where c: "\<And>v w. v \<in> words k \<Longrightarrow> w \<in> words k \<Longrightarrow> word A v ** Z ** adj (word A w) = mscale (c v w) Z" by metis
  have "\<exists>v\<in>words k. \<exists>w\<in>words k. c v w \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence z: "word A v ** Z ** adj (word A w) = 0" if "v \<in> words k" "w \<in> words k" for v w using c[OF that] that by (auto simp: vec_eq_iff)
    have "Z ** adj (word A w) = 0" if w: "w \<in> words k" for w
    proof -
      have "(\<Sum>v\<in>words k. adj (word A v) ** word A v) ** (Z ** adj (word A w)) = (\<Sum>v\<in>words k. adj (word A v) ** (word A v ** Z ** adj (word A w)))"
        unfolding matrix_sum_mult by (simp only: matrix_mul_assoc)
      also have "\<dots> = 0" using z[OF _ w] by simp
      finally show ?thesis unfolding words_isometry[OF ch] by simp
    qed
    hence "Z ** (\<Sum>w\<in>words k. adj (word A w) ** word A w) = 0" unfolding matrix_sum_mult by (simp add: matrix_mul_assoc)
    thus False using Z0 unfolding words_isometry[OF ch] by simp
  qed
  then obtain v0 w0 where v0: "v0 \<in> words k" and w0: "w0 \<in> words k" and nz: "c v0 w0 \<noteq> 0" by blast
  define M where "M = Z ** adj (word A w0)"
  have Mv: "word A v *v (M *v x) = c v w0 *s (Z *v x)" if "v \<in> words k" for v x
  proof -
    have "word A v *v (M *v x) = (word A v ** Z ** adj (word A w0)) *v x" by (simp add: M_def matrix_vector_mul_assoc matrix_mul_assoc)
    thus ?thesis unfolding c[OF that w0] by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)
  qed
  have out: "outer (M *v x) (M *v y) \<in> ?N" if o: "cinner (Z *v y) (Z *v x) = 0" for x y
    unfolding power_system_words perp_span
  proof -
    have "hs (adj (word A v) ** word A w) (outer (M *v x) (M *v y)) = 0" if "v \<in> words k" "w \<in> words k" for v w
    proof -
      have "hs (adj (word A v) ** word A w) (outer (M *v x) (M *v y)) = cinner (adj (word A v) *v (word A w *v (M *v y))) (M *v x)"
        by (simp only: hs_outer_general matrix_vector_mul_assoc matrix_mul_assoc)
      also have "\<dots> = cinner (word A w *v (M *v y)) (word A v *v (M *v x))" by (rule cinner_adj_left)
      also have "\<dots> = 0" unfolding Mv[OF that(1)] Mv[OF that(2)] using o by (simp add: cinner_scale_left cinner_scale_right)
      finally show ?thesis .
    qed
    thus "outer (M *v x) (M *v y) \<in> perp {adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}" unfolding perp_def by blast
  qed
  have rank_one: "Z \<noteq> outer u v" for u v using traceless_rank_one[OF _ tr a] Z0 by blast
  have zero: "Z *v x = 0 \<or> Z *v y = 0" if o: "cinner (Z *v y) (Z *v x) = 0" for x y
  proof (rule ccontr)
    assume h: "\<not> ?thesis"
    have n: "M *v x \<noteq> 0" if "Z *v x \<noteq> 0" for x
    proof
      assume "M *v x = 0"
      hence "c v0 w0 *s (Z *v x) = 0" using Mv[OF v0, of x] by simp
      thus False using nz that by (simp add: vec_eq_iff)
    qed
    obtain b where b: "outer (M *v x) (M *v y) = mscale b Z" using out[OF o] N by blast
    obtain i j where "(M *v x) $ i \<noteq> 0" "(M *v y) $ j \<noteq> 0" using n h by (metis vec_eq_iff zero_index)
    hence "outer (M *v x) (M *v y) $ i $ j \<noteq> 0" by (simp add: outer_def)
    hence "b \<noteq> 0" unfolding b by auto
    hence "Z = outer ((1 / b) *s (M *v x)) (M *v y)" using arg_cong[OF b, of "mscale (1 / b)"] by (simp add: vec_eq_iff outer_def)
    thus False using rank_one by blast
  qed
  have "\<exists>x. Z *v x \<noteq> 0" using Z0 by (metis matrix_eq matrix_vector_mult_0)
  then obtain x where x: "Z *v x \<noteq> 0" by blast
  let ?u = "Z *v x"
  have uu: "cinner ?u ?u \<noteq> 0" using x by (simp add: cinner_self_zero)
  have col: "Z *v y = (cinner ?u (Z *v y) / cinner ?u ?u) *s ?u" for y
  proof -
    define t where "t = cinner ?u (Z *v y) / cinner ?u ?u"
    have e: "Z *v (y - t *s x) = Z *v y - t *s ?u"
      by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left sum_subtractf algebra_simps)
    have "cinner ?u (Z *v (y - t *s x)) = 0" unfolding e using uu by (simp add: t_def cinner_diff cinner_scale_right)
    hence "cinner (Z *v (y - t *s x)) ?u = 0" by (subst cinner_commute) simp
    hence "Z *v (y - t *s x) = 0" using zero x by blast
    thus ?thesis unfolding e t_def[symmetric] by simp
  qed
  have "Z = outer ?u (\<chi> j. cnj (cinner ?u (Z *v axis j 1) / cinner ?u ?u))"
  proof -
    have "Z $ i $ j = (Z *v axis j 1) $ i" for i j by (simp add: matrix_vector_mult_def axis_def if_distrib cong: if_cong)
    hence "Z $ i $ j = (cinner ?u (Z *v axis j 1) / cinner ?u ?u) * ?u $ i" for i j using arg_cong[OF col[of "axis j 1"], of "\<lambda>v. v $ i"] by simp
    thus ?thesis by (simp add: vec_eq_iff outer_def mult.commute)
  qed
  thus False using rank_one by blast
qed

theorem finite_test_for_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes A: "channel A" and B: "channel B"
    and eq: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> CARD('d)\<^sup>2 - 2 \<Longrightarrow> power_system A k = power_system B k"
  shows "power_system A k = power_system B k"
proof (rule ccontr)
  assume "power_system A k \<noteq> power_system B k"
  define n where "n = (LEAST k. power_system A k \<noteq> power_system B k)"
  have n: "power_system A n \<noteq> power_system B n" unfolding n_def by (rule LeastI) fact
  have less: "power_system A j = power_system B j" if "j < n" for j using not_less_Least that unfolding n_def by blast
  have "n \<noteq> 0" using n by (metis power_system.simps(1))
  then obtain m where m: "n = Suc m" using not0_implies_Suc by blast
  have mb: "CARD('d)\<^sup>2 \<le> m + 2" using eq[of n] n m by (cases "n \<le> CARD('d)\<^sup>2 - 2") auto
  have grow: "power_system A j \<noteq> power_system A (Suc j)" if "j < m" for j
  proof
    assume e: "power_system A j = power_system A (Suc j)"
    hence e': "power_system B j = power_system B (Suc j)" using less[of j] less[of "Suc j"] that m by simp
    have "n = j + (n - j)" using that m by simp
    hence "power_system A n = power_system A j" "power_system B n = power_system B j" using power_system_constant[OF e] power_system_constant[OF e'] by metis+
    thus False using n less[of j] that m by simp
  qed
  have dims: "j \<le> m \<Longrightarrow> j + 1 \<le> mspace.dim (power_system A j)" for j
  proof (induction j)
    case 0
    have "mspace.dim (power_system A 0) \<noteq> 0"
    proof
      assume "mspace.dim (power_system A 0) = 0"
      hence "mat 1 \<in> {0 :: complex ^ 'd ^ 'd}" using one_in_power_system[OF A, of 0] unfolding mspace.dim_eq_0 by blast
      hence "(mat 1 :: complex ^ 'd ^ 'd) $ i $ i = 0" for i by simp
      thus False by (simp add: mat_def)
    qed
    thus ?case by linarith
  next
    case (Suc j)
    have "power_system A j \<subset> power_system A (Suc j)" using power_system_Suc[OF A, of j] grow[of j] Suc.prems by (intro psubsetI) simp_all
    hence "mspace.dim (power_system A j) < mspace.dim (power_system A (Suc j))"
      by (intro mspace.dim_psubset) (simp only: mspace.span_eq_iff[THEN iffD2, OF subspace_power_system])
    thus ?case using Suc by linarith
  qed
  have AB: "power_system A m = power_system B m" using less m by simp
  have up: "mspace.dim (power_system A m) \<le> CARD('d) * CARD('d)" using dim_perp[OF subspace_power_system[of A m]] by linarith
  have "CARD('d) * CARD('d) \<le> mspace.dim (power_system A m) + 1" using dims[of m] mb by (simp add: power2_eq_square)
  then consider "mspace.dim (power_system A m) = CARD('d) * CARD('d) - 1" | "mspace.dim (power_system A m) = CARD('d) * CARD('d)" using up by linarith
  thus False
  proof cases
    case 1
    thus ?thesis using codimension_one_step[OF A 1] codimension_one_step[OF B, of m] n unfolding m AB by simp
  next
    case 2
    have "power_system A m = UNIV"
      by (rule mspace.subspace_dim_equal[OF subspace_power_system mspace.subspace_UNIV subset_UNIV]) (simp only: dim_matrices 2)
    thus ?thesis using power_system_Suc[OF A, of m] power_system_Suc[OF B, of m] n unfolding m AB by auto
  qed
qed

end

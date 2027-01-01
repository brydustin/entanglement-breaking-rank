theory Eigenbasis_Theorem
  imports Eigenbasis_Relations
begin

section \<open>The common eigenbasis of a decomposition\<close>

lemma dim_hermitian:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "dim {A :: complex ^ 'd ^ 'd. adj A = A} = CARD('d \<times> 'd)"
proof -
  let ?X = "\<lambda>k. outer (x k) (x k)" and ?S = "{A :: complex ^ 'd ^ 'd. adj A = A}"
  have D2: "2 \<le> real CARD('d)" using d by simp
  note b = parameter_bounds[OF t1 tl D2]
  note dX = dual_coeff_x[OF N t0 t1 tl d]
  have inj: "inj ?X"
  proof
    fix j k assume "?X j = ?X k"
    hence "dual_coeff t y j (?X j) = dual_coeff t y j (?X k)" by simp
    thus "j = k" unfolding dX by (simp split: if_splits)
  qed
  have ind: "independent (range ?X)"
  proof (rule independent_if_scalars_zero)
    fix c v assume s: "(\<Sum>v\<in>range ?X. c v *\<^sub>R v) = 0" and "v \<in> range ?X"
    then obtain j where v: "v = ?X j" by blast
    have "(\<Sum>k\<in>UNIV. c (?X k) *\<^sub>R ?X k) = 0" using s unfolding sum.reindex[OF inj] by simp
    hence "dual_coeff t y j (\<Sum>k\<in>UNIV. c (?X k) *\<^sub>R ?X k) = 0" using linear_0[OF linear_dual_coeff] by simp
    hence "(\<Sum>k\<in>UNIV. c (?X k) * (if j = k then 1 else 0)) = 0"
      unfolding linear_sum[OF linear_dual_coeff] linear_scale[OF linear_dual_coeff] dX by simp
    moreover have "(\<Sum>k\<in>UNIV. c (?X k) * (if j = k then 1 else 0)) = (\<Sum>k\<in>UNIV. if j = k then c (?X k) else 0)"
      by (intro sum.cong refl) simp
    ultimately show "c v = 0" unfolding v by (simp only: sum.delta' finite UNIV_I if_True)
  qed simp
  have "?S \<subseteq> span (range ?X)"
  proof
    fix A :: "complex ^ 'd ^ 'd" assume "A \<in> ?S"
    hence "A = (\<Sum>k\<in>UNIV. dual_coeff t y k A *\<^sub>R ?X k)" using hermitian_expansion[OF N b(1) t0] by blast
    also have "\<dots> \<in> span (range ?X)" by (intro span_sum span_scale span_base rangeI)
    finally show "A \<in> span (range ?X)" .
  qed
  moreover have "range ?X \<subseteq> ?S" by (auto simp: adj_outer)
  ultimately have "dim ?S = card (range ?X)" using ind by (intro dim_unique[of "range ?X"]) auto
  thus ?thesis using card_image[OF inj] by simp
qed

theorem common_eigenbasis:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "\<exists>(B :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd) i0 l.
      B i0 = (1 / sqrt (real CARD('d))) *\<^sub>R mat 1 \<and> (\<forall>i. adj (B i) = B i) \<and> (\<forall>i j. hs (B i) (B j) = (if i = j then 1 else 0)) \<and>
      (\<forall>i. i \<noteq> i0 \<longrightarrow> l i \<noteq> 0 \<and>
        (\<forall>k. cinner (y k) (B i *v x k) = l i * cinner (x k) (B i *v x k)) \<and>
        (\<forall>k. cinner (y k) (B i *v y k) = of_real (t * (cmod (l i))\<^sup>2) * cinner (x k) (B i *v x k)) \<and>
        (\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k)) = 0 \<and>
        (\<forall>j. j \<noteq> i0 \<longrightarrow> (\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k) * cinner (x k) (B j *v x k))
             = (if i = j then of_real (real CARD('d) / (real CARD('d) + t) / (cmod (l i))\<^sup>2) else 0)))"
proof -
  let ?D = "real CARD('d)" and ?f = "re_map t x y" and ?g = "im_map t x y"
  define H where "H = {A :: complex ^ 'd ^ 'd. adj A = A}"
  define S where "S = {A \<in> H. mat 1 \<bullet> A = 0}"
  have D2: "2 \<le> ?D" using d by simp
  note Y = maps_symmetric[OF N t0 t1 tl d] and M1 = maps_one[OF N t0 t1 tl d]
  have one: "adj (mat 1 :: complex ^ 'd ^ 'd) = mat 1" by (simp add: adj_def mat_def vec_eq_iff)
  have sH: "subspace H" unfolding H_def by (rule subspace_hermitian)
  have sS: "subspace S" using sH unfolding S_def subspace_def by (simp add: inner_add_right)
  have fS: "?f A \<in> S" "?g A \<in> S" if "A \<in> S" for A
  proof -
    have A: "adj A = A" "mat 1 \<bullet> A = 0" using that by (simp_all add: S_def H_def)
    show "?f A \<in> S" "?g A \<in> S" using Y(1,2)[OF one A(1)] unfolding M1 by (simp_all add: S_def H_def adj_maps A(2))
  qed
  obtain E where E: "finite E" "E \<subseteq> S" "span E = S" "pairwise orthogonal E"
    and ev: "\<And>v. v \<in> E \<Longrightarrow> norm v = 1 \<and> (\<exists>\<alpha> \<beta>. ?f v = \<alpha> *\<^sub>R v \<and> ?g v = \<beta> *\<^sub>R v)"
  proof -
    have "\<exists>E. finite E \<and> E \<subseteq> S \<and> span E = S \<and> pairwise orthogonal E \<and> (\<forall>v\<in>E. norm v = 1 \<and> (\<exists>\<alpha> \<beta>. ?f v = \<alpha> *\<^sub>R v \<and> ?g v = \<beta> *\<^sub>R v))"
      by (rule joint_eigenbasis[OF linear_maps sS])
        (use fS Y(1,2) maps_commute[OF N t0 t1 tl d] in \<open>simp_all add: S_def H_def\<close>)
    thus thesis using that by blast
  qed
  define B0 where "B0 = (1 / sqrt ?D) *\<^sub>R (mat 1 :: complex ^ 'd ^ 'd)"
  have tr1: "mat 1 \<bullet> (mat 1 :: complex ^ 'd ^ 'd) = ?D" unfolding one_inner by (simp add: trace_def mat_def)
  have B0: "B0 \<in> H" "B0 \<bullet> B0 = 1" "\<And>v. v \<in> S \<Longrightarrow> B0 \<bullet> v = 0"
  proof -
    show "B0 \<in> H" unfolding B0_def by (rule subspace_scale[OF sH]) (simp add: H_def one)
    show "B0 \<bullet> B0 = 1" unfolding B0_def using tr1 D2 by (simp add: real_sqrt_mult_self field_simps)
    show "B0 \<bullet> v = 0" if "v \<in> S" for v using that by (simp add: B0_def S_def)
  qed
  have n1: "v \<bullet> v = 1" if "v \<in> E" for v using ev[OF that] by (simp add: norm_eq_1)
  have B0E: "B0 \<notin> E" using B0(2,3) E(2) by force
  let ?C = "insert B0 E"
  have orth: "pairwise orthogonal ?C"
    unfolding pairwise_insert using E(2,4) B0(3) by (auto simp: orthogonal_def inner_commute)
  have nz: "0 \<notin> ?C" using B0(2) n1 by force
  have ind: "independent ?C" by (rule pairwise_orthogonal_independent[OF orth nz])
  have CH: "?C \<subseteq> H" using B0(1) E(2) by (auto simp: S_def)
  have HC: "H \<subseteq> span ?C"
  proof
    fix A assume A: "A \<in> H"
    have "A - (A \<bullet> B0) *\<^sub>R B0 \<in> S"
    proof -
      have "A - (A \<bullet> B0) *\<^sub>R B0 \<in> H" by (intro subspace_diff[OF sH] subspace_scale[OF sH] A B0(1))
      moreover have "B0 \<bullet> (A - (A \<bullet> B0) *\<^sub>R B0) = 0" using B0(2) by (simp add: inner_diff_right inner_commute)
      hence "mat 1 \<bullet> (A - (A \<bullet> B0) *\<^sub>R B0) = 0" using D2 by (simp add: B0_def)
      ultimately show ?thesis by (simp add: S_def)
    qed
    hence 1: "A - (A \<bullet> B0) *\<^sub>R B0 \<in> span ?C" using span_mono[of E ?C] E(3) by blast
    have "(A - (A \<bullet> B0) *\<^sub>R B0) + (A \<bullet> B0) *\<^sub>R B0 \<in> span ?C" by (intro span_add[OF 1] span_scale span_base) simp
    thus "A \<in> span ?C" by simp
  qed
  have "card ?C = dim H" using dim_unique[OF CH HC ind refl] by simp
  hence card: "card ?C = CARD('d \<times> 'd)" using dim_hermitian[OF N t0 t1 tl d] by (simp add: H_def)
  obtain B where B: "bij_betw B (UNIV :: ('d \<times> 'd) set) ?C"
    using finite_same_card_bij[of "UNIV :: ('d \<times> 'd) set" ?C] card E(1) by auto
  have BC: "B i \<in> ?C" for i using B unfolding bij_betw_def by blast
  have Bi: "B i = B j \<longleftrightarrow> i = j" for i j using B unfolding bij_betw_def by (auto dest: injD)
  obtain i0 where i0: "B i0 = B0" using B unfolding bij_betw_def by (metis imageE insertI1)
  have herm: "adj (B i) = B i" for i
  proof -
    have "B i \<in> H" using BC CH by blast
    thus ?thesis by (simp add: H_def)
  qed
  have on: "hs (B i) (B j) = (if i = j then 1 else 0)" for i j
  proof (cases "i = j")
    case True
    have "B i \<bullet> B i = 1" using BC[of i] B0(2) n1 by auto
    thus ?thesis using True hs_hermitian[OF herm herm, of i i] by simp
  next
    case False
    hence "B i \<bullet> B j = 0" using pairwiseD[OF orth BC[of i] BC[of j]] Bi by (simp add: orthogonal_def)
    thus ?thesis using False hs_hermitian[OF herm herm, of i j] by simp
  qed
  have BE: "B i \<in> E" if "i \<noteq> i0" for i using BC[of i] Bi[of i i0] that i0 by auto
  have "\<exists>\<alpha> \<beta>. i \<noteq> i0 \<longrightarrow> ?f (B i) = \<alpha> *\<^sub>R B i \<and> ?g (B i) = \<beta> *\<^sub>R B i" for i using ev[OF BE[of i]] by blast
  then obtain \<alpha> \<beta> where ab: "\<And>i. i \<noteq> i0 \<Longrightarrow> ?f (B i) = \<alpha> i *\<^sub>R B i \<and> ?g (B i) = \<beta> i *\<^sub>R B i" by metis
  define l where "l i = Complex (\<alpha> i) (\<beta> i)" for i
  have rel: "l i \<noteq> 0 \<and>
        (\<forall>k. cinner (y k) (B i *v x k) = l i * cinner (x k) (B i *v x k)) \<and>
        (\<forall>k. cinner (y k) (B i *v y k) = of_real (t * (cmod (l i))\<^sup>2) * cinner (x k) (B i *v x k)) \<and>
        (\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k)) = 0 \<and>
        (\<forall>j. j \<noteq> i0 \<longrightarrow> (\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k) * cinner (x k) (B j *v x k))
             = (if i = j then of_real (?D / (?D + t) / (cmod (l i))\<^sup>2) else 0))" if i: "i \<noteq> i0" for i
  proof -
    have "B i \<in> S" using BE[OF i] E(2) by blast
    hence B1: "trace (B i) = 0" using trace_hermitian[OF herm, of i] by (simp add: S_def one_inner)
    have B2: "B i \<noteq> 0" using n1[OF BE[OF i]] by auto
    note R = eigen_relations[OF N t0 t1 tl d herm B1 B2 conjunct1[OF ab[OF i]] conjunct2[OF ab[OF i]], folded l_def]
    show ?thesis
    proof (intro conjI allI impI)
      fix j
      have "(\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k) * cinner (x k) (B j *v x k)) = (\<Sum>k\<in>UNIV. cinner (x k) (B j *v x k) * cinner (x k) (B i *v x k))"
        by (intro sum.cong refl) (rule mult.commute)
      also have "\<dots> = (if i = j then of_real (?D / (?D + t) / (cmod (l i))\<^sup>2) else 0)"
        unfolding R(5)[OF herm] on by simp
      finally show "(\<Sum>k\<in>UNIV. cinner (x k) (B i *v x k) * cinner (x k) (B j *v x k)) = (if i = j then of_real (?D / (?D + t) / (cmod (l i))\<^sup>2) else 0)" .
    qed (rule R)+
  qed
  show ?thesis
    by (rule exI[of _ B], rule exI[of _ i0], rule exI[of _ l]) (use i0 herm on rel in \<open>auto simp: B0_def\<close>)
qed

subsection \<open>Compressions to the planes\<close>

text \<open>Let $V_k$ be the matrices with $V_k\xi=x_k$ and $V_k\eta=y_k$.  Then all the matrices
$V_k^*B_iV_k$ with the same $i\ne0$ are real multiples of one Hermitian matrix.\<close>

lemma cinner_compression: "cinner u ((adj V ** B ** V) *v v) = cinner (V *v u) (B *v (V *v v))"
proof -
  have a: "cinner u (adj W *v w) = cinner (W *v u) w" for W :: "complex ^ 'a ^ 'b" and u w
    unfolding cinner_def adj_def matrix_vector_mult_def vec_lambda_beta sum_distrib_left cnj_sum sum_distrib_right
    by (subst sum.swap) (intro sum.cong refl, simp add: mult_ac)
  show ?thesis unfolding matrix_vector_mul_assoc[symmetric] a ..
qed

theorem compressions_proportional:
  fixes V :: "'k \<Rightarrow> complex ^ 2 ^ 'd::finite" and B :: "complex ^ 'd ^ 'd"
  assumes V: "\<And>k. V k *v \<xi> = x k" "\<And>k. V k *v \<eta> = y k" and i: "\<xi> $ 1 * \<eta> $ 2 - \<eta> $ 1 * \<xi> $ 2 \<noteq> 0" and B: "adj B = B"
    and r: "\<And>k. cinner (y k) (B *v x k) = l * cinner (x k) (B *v x k)" "\<And>k. cinner (y k) (B *v y k) = of_real c * cinner (x k) (B *v x k)"
  shows "\<exists>H. adj H = H \<and> (\<forall>k. adj (V k) ** B ** V k = Re (cinner (x k) (B *v x k)) *\<^sub>R H)"
proof -
  define P :: "complex ^ 2 ^ 2" where "P = (\<chi> i j. if j = 1 then \<xi> $ i else \<eta> $ i)"
  define G :: "complex ^ 2 ^ 2" where "G = (\<chi> i j. if i = 1 then (if j = 1 then 1 else cnj l) else (if j = 1 then l else of_real c))"
  have "Determinants.det P \<noteq> 0" using i by (simp add: det_2 P_def)
  then obtain Q where Q: "P ** Q = mat 1" unfolding invertible_det_nz[symmetric] invertible_def by blast
  have Q': "adj Q ** adj P = mat 1" unfolding adj_mult[symmetric] Q by (simp add: adj_def mat_def vec_eq_iff)
  have rr: "cinner (x k) (B *v x k) = of_real (Re (cinner (x k) (B *v x k)))" for k unfolding hs_outer_self[OF B] by simp
  have xy: "cinner (x k) (B *v y k) = cnj l * cinner (x k) (B *v x k)" for k
  proof -
    have "cinner (x k) (B *v y k) = cnj (cinner (y k) (B *v x k))"
      unfolding hs_outer[OF B, symmetric] hs_commute[of _ B] unfolding hs_def cnj_sum
      by (subst sum.swap) (intro sum.cong refl, simp add: outer_def hermitian_entry[OF B] mult_ac)
    thus ?thesis unfolding r using rr[of k] by (metis complex_cnj_complex_of_real complex_cnj_mult)
  qed
  have PP: "(adj P ** M ** P) $ i $ j = cinner (if i = 1 then \<xi> else \<eta>) (M *v (if j = 1 then \<xi> else \<eta>))" for M i j
  proof -
    have c: "(\<chi> a. P $ a $ j) = (if j = 1 then \<xi> else \<eta>)" for j by (simp add: P_def vec_eq_iff)
    have "(adj P ** M ** P) $ i $ j = cinner (\<chi> a. P $ a $ i) (M *v (\<chi> a. P $ a $ j))"
      unfolding matrix_mul_assoc[symmetric] by (simp add: matrix_matrix_mult_def matrix_vector_mult_def cinner_def adj_def)
    thus ?thesis unfolding c .
  qed
  have "adj (V k) ** B ** V k = Re (cinner (x k) (B *v x k)) *\<^sub>R (adj Q ** G ** Q)" for k
  proof -
    let ?M = "adj (V k) ** B ** V k" and ?r = "Re (cinner (x k) (B *v x k))"
    have "(adj P ** ?M ** P) $ i $ j = (?r *\<^sub>R G) $ i $ j" for i j
      unfolding PP cinner_compression using rr[of k] exhaust_2[of i] exhaust_2[of j]
      by (auto simp: V r xy G_def scaleR_conv_of_real[of _ "_ :: complex"] mult.commute)
    hence PG: "adj P ** ?M ** P = ?r *\<^sub>R G" by (simp add: vec_eq_iff)
    have "?M = (adj Q ** adj P) ** ?M ** (P ** Q)" unfolding Q Q' by simp
    also have "\<dots> = adj Q ** (adj P ** ?M ** P) ** Q" by (simp only: matrix_mul_assoc)
    also have "\<dots> = ?r *\<^sub>R (adj Q ** G ** Q)" unfolding PG by (simp add: scalar_matrix_assoc matrix_scalar_ac)
    finally show ?thesis .
  qed
  moreover have "adj G = G" by (simp add: adj_def G_def vec_eq_iff)
  hence "adj (adj Q ** G ** Q) = adj Q ** G ** Q" by (simp add: adj_mult matrix_mul_assoc)
  ultimately show ?thesis by blast
qed

end

theory Limits_At_Zero
  imports Rigid_Overlaps
begin

section \<open>Limits of decompositions as $t\to0$\<close>

definition zero_limit :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> bool" where
  "zero_limit t x y X Y \<longleftrightarrow>
     (\<forall>n. normal_decomposition (t n) (x n) (y n) \<and> t n \<noteq> 0 \<and> t n < 1 \<and> - 1 \<le> t n * real CARD('d)) \<and> t \<longlonglongrightarrow> 0 \<and>
     (\<forall>k. (\<lambda>n. x n k) \<longlonglongrightarrow> X k) \<and> (\<forall>k. (\<lambda>n. y n k) \<longlonglongrightarrow> Y k)"

lemma zero_limitD:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes "zero_limit t x y X Y"
  shows "normal_decomposition (t n) (x n) (y n)" "t n \<noteq> 0" "t n < 1" "- 1 \<le> t n * real CARD('d)" "t \<longlonglongrightarrow> 0"
    "(\<lambda>n. x n k) \<longlonglongrightarrow> X k" "(\<lambda>n. y n k) \<longlonglongrightarrow> Y k"
  using assms unfolding zero_limit_def by blast+

text \<open>The vectors $x_k\otimes y_k$ of a limit are orthonormal, and every $x_j$ is unbiased to every $y_k$.\<close>

lemma zero_limit_relations:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)"
  shows "cinner (X k) (X k) = 1" "cinner (Y k) (Y k) = 1" "cinner (Y k) (X k) = of_real (1 / sqrt CARD('d))"
    "j \<noteq> k \<Longrightarrow> cinner (X j) (X k) * cinner (Y k) (Y j) = 0" "(cmod (cinner (X j) (Y k)))\<^sup>2 = 1 / CARD('d)"
proof -
  note D = zero_limitD[OF Z]
  have D0: "0 < real CARD('d)" by simp
  show "cinner (X k) (X k) = 1" using LIMSEQ_unique[OF tendsto_cinner[OF D(6) D(6)], of k k 1] by (simp add: normal_decompositionD(1)[OF D(1)])
  show "cinner (Y k) (Y k) = 1" using LIMSEQ_unique[OF tendsto_cinner[OF D(7) D(7)], of k k 1] by (simp add: normal_decompositionD(2)[OF D(1)])
  have yx: "cinner (Y k) (X k) = of_real (1 / sqrt CARD('d))" for k
    by (rule LIMSEQ_unique[OF tendsto_cinner[OF D(7) D(6)]]) (unfold normal_decompositionD(3)[OF D(1)], intro tendsto_of_real nu_tendsto[OF D(5) D0])
  show "cinner (Y k) (X k) = of_real (1 / sqrt CARD('d))" by (rule yx)
  show "cinner (X j) (X k) * cinner (Y k) (Y j) = 0" if "j \<noteq> k"
  proof (rule LIMSEQ_unique[OF tendsto_mult[OF tendsto_cinner[OF D(6) D(6)] tendsto_cinner[OF D(7) D(7)]]])
    show "(\<lambda>n. cinner (x n j) (x n k) * cinner (y n k) (y n j)) \<longlonglongrightarrow> 0"
      unfolding normal_decompositionD(4)[OF D(1) that] using tendsto_of_real[OF tau_tendsto[OF D(5) D0], where 'a = complex] by simp
  qed
  show "(cmod (cinner (X j) (Y k)))\<^sup>2 = 1 / CARD('d)"
  proof (cases "j = k")
    case True
    have "cmod (cinner (X k) (Y k)) = 1 / sqrt CARD('d)" unfolding cmod_cinner_commute[of "X k"] yx by (simp add: norm_divide)
    thus ?thesis unfolding True by (simp add: power_divide)
  next
    case False
    have b: "0 < real CARD('d) + t n" "(t n)\<^sup>2 \<noteq> 1" for n using parameter_bounds(1,2)[OF D(3,4)[of n]] d by simp_all
    have "(cmod (cinner (x n j) (y n k)))\<^sup>2 = 1 / (real CARD('d) + t n)" for n
      by (rule normal_relations(3)[OF D(1,2) b(2,1) False])
    moreover have "(\<lambda>n. (cmod (cinner (x n j) (y n k)))\<^sup>2) \<longlonglongrightarrow> (cmod (cinner (X j) (Y k)))\<^sup>2" by (intro tendsto_intros tendsto_cinner D)
    moreover have "(\<lambda>n. 1 / (real CARD('d) + t n)) \<longlonglongrightarrow> 1 / (real CARD('d) + 0)" by (intro tendsto_intros D(5)) simp
    ultimately show ?thesis using LIMSEQ_unique by fastforce
  qed
qed

lemma normal_decomposition_reindex:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and b: "bij \<pi>"
  shows "normal_decomposition t (\<lambda>k. x (\<pi> k)) (\<lambda>k. y (\<pi> k))"
proof -
  note ND = normal_decompositionD[OF N]
  have inj: "\<pi> j = \<pi> k \<longleftrightarrow> j = k" for j k using b by (auto simp: bij_def inj_eq)
  have s: "(\<Sum>m\<in>UNIV. h (\<pi> m)) = (\<Sum>m\<in>UNIV. h m)" for h :: "'d \<times> 'd \<Rightarrow> complex" by (rule sum.reindex_bij_betw[OF b])
  show ?thesis unfolding normal_decomposition_def s[of "\<lambda>m. x m $ _ * cnj (x m $ _) * (y m $ _ * cnj (y m $ _))"] using ND by (simp add: inj)
qed

text \<open>Part (b): the $x_k$ and the $y_k$ of a limit do not both belong to an orthonormal basis, up to phases.\<close>

theorem limit_not_in_two_bases:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e f :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "4 \<le> CARD('d)"
    and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and f: "\<And>j l. cinner (f j) (f l) = (if j = l then 1 else 0)"
    and X: "\<And>k. \<exists>i c. X k = c *s e i" and Y: "\<And>k. \<exists>j c. Y k = c *s f j"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  note D = zero_limitD[OF Z] and R = zero_limit_relations[OF Z d2]
  obtain a c where a: "\<And>k. X k = c k *s e (a k)" using X by metis
  obtain b s where b: "\<And>k. Y k = s k *s f (b k)" using Y by metis
  have unit: "cmod z = 1" if "cinner (z *s v) (z *s v) = 1" "cinner v v = 1" for z and v :: "complex ^ 'd"
  proof -
    have "cnj z * z = 1" using that by (simp add: cinner_scale_left cinner_scale_right mult.commute)
    hence "complex_of_real ((cmod z)\<^sup>2) = 1" using complex_norm_square[of z] by (simp add: mult.commute)
    hence "(cmod z)\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
    thus ?thesis using norm_ge_zero[of z] by (auto simp: power2_eq_1_iff)
  qed
  have c: "cmod (c k) = 1" for k by (rule unit[OF R(1)[of k, unfolded a]]) (simp add: e)
  have s: "cmod (s k) = 1" for k by (rule unit[OF R(2)[of k, unfolded b]]) (simp add: f)
  define \<pi> where "\<pi> k = (a k, b k)" for k
  have "inj \<pi>"
  proof (rule injI, rule ccontr)
    fix j k assume h: "\<pi> j = \<pi> k" "j \<noteq> k"
    have "cmod (cinner (X j) (X k) * cinner (Y k) (Y j)) = 1" using h(1) unfolding \<pi>_def a b
      by (simp add: cinner_scale_left cinner_scale_right e f norm_mult c s)
    thus False unfolding R(4)[OF h(2)] by simp
  qed
  hence bij: "bij \<pi>" by (simp add: bij_def finite_UNIV_inj_surj)
  let ?q = "inv \<pi>"
  have q: "a (?q (i, j)) = i" "b (?q (i, j)) = j" for i j using surj_f_inv_f[OF bij_is_surj[OF bij], of "(i, j)"] unfolding \<pi>_def by simp_all
  have "product_limit t (\<lambda>n k. x n (?q k)) (\<lambda>n k. y n (?q k)) e f (\<lambda>i j. c (?q (i, j))) (\<lambda>i j. s (?q (i, j)))"
    unfolding product_limit_def
  proof (intro conjI allI)
    show "normal_decomposition (t n) (\<lambda>k. x n (?q k)) (\<lambda>k. y n (?q k))" for n by (rule normal_decomposition_reindex[OF D(1) bij_imp_bij_inv[OF bij]])
    show "(\<lambda>n. x n (?q (i, j))) \<longlonglongrightarrow> c (?q (i, j)) *s e i" for i j using D(6)[of "?q (i, j)"] unfolding a q .
    show "(\<lambda>n. y n (?q (i, j))) \<longlonglongrightarrow> s (?q (i, j)) *s f j" for i j using D(7)[of "?q (i, j)"] unfolding b q .
  qed (simp_all add: D e f c s)
  thus False using no_product_limit[OF d] by blast
qed

end

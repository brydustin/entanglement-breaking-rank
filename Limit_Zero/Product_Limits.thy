theory Product_Limits
  imports Near_Orthonormal_Frames
begin

section \<open>Limits in which both factors lie in orthonormal bases\<close>

lemma cocycle_rigidity:
  fixes \<alpha> :: "'j \<Rightarrow> 'j \<Rightarrow> complex" and w :: "'j \<Rightarrow> complex"
  assumes coc: "\<And>j r l. \<alpha> j l = \<alpha> j r + \<alpha> r l" and w: "\<And>j. cmod (w j) = 1" and dir: "\<And>j l. \<alpha> j l * (w j * w l) = cnj (\<alpha> j l)" and ab: "w a \<noteq> w b"
  shows "\<exists>\<rho>. \<forall>j l. cmod (\<alpha> j l) = \<bar>\<rho>\<bar> * cmod (w j - w l)"
proof -
  have ww: "cnj (w j) * w j = 1" for j using complex_norm_square[of "w j"] w[of j] by (simp add: mult.commute)
  define \<beta> where "\<beta> j l = \<i> * (cnj (w j) - cnj (w l))" for j l
  have bd: "\<beta> j l * (w j * w l) = cnj (\<beta> j l)" for j l
  proof -
    have "\<beta> j l * (w j * w l) = \<i> * ((cnj (w j) * w j) * w l - (cnj (w l) * w l) * w j)" unfolding \<beta>_def by (simp add: algebra_simps)
    thus ?thesis unfolding ww \<beta>_def by (simp add: algebra_simps)
  qed
  have b0: "\<beta> a b \<noteq> 0" using ab unfolding \<beta>_def by simp
  have w0: "w j \<noteq> 0" for j using w[of j] by auto
  define c where "c = \<alpha> a b / \<beta> a b"
  have "cnj c = (\<alpha> a b * (w a * w b)) / (\<beta> a b * (w a * w b))" unfolding c_def dir bd by simp
  also have "\<dots> = c" unfolding c_def using w0 by simp
  finally have "c \<in> \<real>" by (simp add: complex_is_Real_iff complex_eq_iff)
  then obtain \<rho> where r: "c = of_real \<rho>" by (auto elim: Reals_cases)
  define \<gamma> where "\<gamma> j l = \<alpha> j l - of_real \<rho> * \<beta> j l" for j l
  have gc: "\<gamma> j l = \<gamma> j r + \<gamma> r l" for j r l unfolding \<gamma>_def \<beta>_def by (subst coc[of j l r]) (simp add: algebra_simps)
  have gd: "\<gamma> j l * (w j * w l) = cnj (\<gamma> j l)" for j l unfolding \<gamma>_def using dir[of j l] bd[of j l] by (simp add: left_diff_distrib mult.assoc)
  have g0: "\<gamma> a b = 0" using b0 r unfolding \<gamma>_def c_def by (simp add: field_simps)
  have g1: "\<gamma> j j = 0" for j using gc[of j j j] by simp
  have g2: "\<gamma> j l = - \<gamma> l j" for j l using gc[of j j l] g1[of j] by (simp add: eq_neg_iff_add_eq_0)
  have g3: "\<gamma> j a = 0" for j
  proof -
    have e: "\<gamma> j a = \<gamma> j b" using gc[of j a b] g0 g2[of b a] by simp
    have "\<gamma> j a * (w j * w a) = \<gamma> j a * (w j * w b)" using gd[of j a] gd[of j b] unfolding e by simp
    thus ?thesis using ab w0[of j] by simp
  qed
  have "\<gamma> j l = 0" for j l using gc[of j l a] g3[of j] g3[of l] g2[of a l] by simp
  hence "\<alpha> j l = of_real \<rho> * \<beta> j l" for j l unfolding \<gamma>_def by (metis eq_iff_diff_eq_0)
  moreover have "cmod (\<beta> j l) = cmod (w j - w l)" for j l
    unfolding \<beta>_def norm_mult by (simp flip: complex_cnj_diff)
  ultimately show ?thesis by (intro exI[of _ \<rho>]) (simp add: norm_mult)
qed

definition product_limit :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow>
    ('d \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> complex) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> complex) \<Rightarrow> bool" where
  "product_limit t x y e f \<phi> \<theta> \<longleftrightarrow>
     (\<forall>n. normal_decomposition (t n) (x n) (y n) \<and> t n \<noteq> 0 \<and> t n < 1 \<and> - 1 \<le> t n * real CARD('d)) \<and> t \<longlonglongrightarrow> 0 \<and>
     (\<forall>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<and> (\<forall>j l. cinner (f j) (f l) = (if j = l then 1 else 0)) \<and>
     (\<forall>i j. cmod (\<phi> i j) = 1 \<and> cmod (\<theta> i j) = 1) \<and>
     (\<forall>i j. (\<lambda>n. x n (i, j)) \<longlonglongrightarrow> \<phi> i j *s e i) \<and> (\<forall>i j. (\<lambda>n. y n (i, j)) \<longlonglongrightarrow> \<theta> i j *s f j)"

lemma product_limitD:
  assumes "product_limit t x y e f \<phi> \<theta>"
  shows "normal_decomposition (t n) (x n) (y n)" "t n \<noteq> 0" "t n < 1" "- 1 \<le> t n * real CARD('d::finite)" "t \<longlonglongrightarrow> 0"
    "cinner (e i) (e p) = (if i = p then 1 else 0)" "cinner (f j) (f l) = (if j = l then 1 else 0)" "cmod (\<phi> i j) = 1" "cmod (\<theta> i j) = 1"
    "(\<lambda>n. x n (i, j)) \<longlonglongrightarrow> \<phi> i j *s (e i :: complex ^ 'd)" "(\<lambda>n. y n (i, j)) \<longlonglongrightarrow> \<theta> i j *s (f j :: complex ^ 'd)"
  using assms unfolding product_limit_def by blast+

definition minor_of_overlaps :: "('d \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real" where
  "minor_of_overlaps e f i p j l = real CARD('d) * cmod (cinner (e i) (f j) * cinner (e p) (f l) - cinner (e i) (f l) * cinner (e p) (f j))"

lemma parseval:
  fixes e :: "'d \<Rightarrow> complex ^ 'd::finite"
  assumes "\<And>p q. cinner (e p) (e q) = (if p = q then 1 else 0)"
  shows "(\<Sum>q\<in>UNIV. cinner u (e q) * cinner (e q) v) = cinner u v"
  using column_expand[of u e v] column_unitary[OF assms] by simp

lemma tendsto_scale_vector: "f \<longlonglongrightarrow> c \<Longrightarrow> g \<longlonglongrightarrow> v \<Longrightarrow> (\<lambda>n. f n *s g n) \<longlonglongrightarrow> c *s v" for f :: "nat \<Rightarrow> complex" and g :: "nat \<Rightarrow> complex ^ 'd::finite"
  by (rule vec_tendstoI) (simp add: tendsto_mult tendsto_vec_nth)

lemma normal_decomposition_phases:
  assumes N: "normal_decomposition t x y" and c: "\<And>k. cmod (c k) = 1"
  shows "normal_decomposition t (\<lambda>k. c k *s x k) (\<lambda>k. c k *s y k)"
proof -
  note ND = normal_decompositionD[OF N]
  have cc: "cnj (c k) * c k = 1" for k using complex_norm_square[of "c k"] c[of k] by (simp add: mult.commute)
  have cc': "c k * cnj (c k) = 1" for k using cc[of k] by (simp add: mult.commute)
  have 1: "cinner (c k *s u) (c k *s v) = cinner u v" for k and u v :: "complex ^ 'd::finite" by (simp only: cinner_scale_left cinner_scale_right mult.assoc[symmetric] cc cc' mult_1_left)
  have 2: "cinner (c j *s x j) (c k *s x k) * cinner (c k *s y k) (c j *s y j) = cinner (x j) (x k) * cinner (y k) (y j)" for j k
  proof -
    have "cinner (c j *s x j) (c k *s x k) * cinner (c k *s y k) (c j *s y j) = (cnj (c j) * c j) * (cnj (c k) * c k) * (cinner (x j) (x k) * cinner (y k) (y j))"
      by (simp add: cinner_scale_left cinner_scale_right mult_ac)
    thus ?thesis unfolding cc by simp
  qed
  have 3: "(c m *s x m) $ i * cnj ((c m *s x m) $ k) * ((c m *s y m) $ j * cnj ((c m *s y m) $ l)) = x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l))" for m i j k l
  proof -
    have "(c m *s x m) $ i * cnj ((c m *s x m) $ k) * ((c m *s y m) $ j * cnj ((c m *s y m) $ l)) = (c m * cnj (c m)) * (c m * cnj (c m)) * (x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))"
      by (simp add: mult_ac)
    thus ?thesis unfolding cc' by simp
  qed
  show ?thesis using N unfolding normal_decomposition_def 1 2 3 .
qed

lemma tau_tendsto: "t \<longlonglongrightarrow> 0 \<Longrightarrow> D > 0 \<Longrightarrow> (\<lambda>n. tau D (t n)) \<longlonglongrightarrow> 0"
proof -
  assume t: "t \<longlonglongrightarrow> 0" and D: "D > 0"
  have "(\<lambda>n. t n / (D + t n)) \<longlonglongrightarrow> 0 / (D + 0)" using D by (intro tendsto_intros t) simp
  thus ?thesis unfolding tau_def by simp
qed

lemma nu_tendsto: "t \<longlonglongrightarrow> 0 \<Longrightarrow> D > 0 \<Longrightarrow> (\<lambda>n. nu D (t n)) \<longlonglongrightarrow> 1 / sqrt D"
proof -
  assume t: "t \<longlonglongrightarrow> 0" and D: "D > 0"
  have "(\<lambda>n. sqrt ((1 + t n * D) / (D + t n))) \<longlonglongrightarrow> sqrt ((1 + 0 * D) / (D + 0))" using D by (intro tendsto_intros t) simp
  thus ?thesis unfolding nu_def by (simp add: real_sqrt_divide)
qed

end

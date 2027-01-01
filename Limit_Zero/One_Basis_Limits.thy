theory One_Basis_Limits
  imports Clusters_At_Zero Incompatible_Cycles
begin

section \<open>Limits with one factor in an orthonormal basis\<close>

lemma spectral_coordinate:
  assumes "basis_on K y" "j \<in> K"
  shows "cinner (y j) (spectral K y \<beta> *v w) = \<beta> j * cinner (y j) w"
proof -
  have "cinner (y j) (spectral K y \<beta> *v w) = (\<Sum>k\<in>K. if k = j then \<beta> j * cinner (y j) w else 0)"
    unfolding spectral_form using assms by (intro sum.cong refl) (simp add: basis_on_def)
  thus ?thesis using assms by (simp add: basis_on_def)
qed

lemma same_spectral:
  assumes K: "basis_on K y" and K': "basis_on K' y" and eq: "\<And>j l. j \<in> K \<Longrightarrow> l \<in> K' \<Longrightarrow> cinner (y j) (y l) \<noteq> 0 \<Longrightarrow> g j = h l"
  shows "spectral K y g = spectral K' y h"
proof (rule equal_on_basis[OF K'])
  fix l assume l: "l \<in> K'"
  have "cinner (y j) (spectral K y g *v y l) *s y j = cinner (y j) (h l *s y l) *s y j" if "j \<in> K" for j
    unfolding spectral_coordinate[OF K that] cinner_scale_right using eq[OF that l] by (cases "cinner (y j) (y l) = 0") simp_all
  hence "(\<Sum>j\<in>K. cinner (y j) (spectral K y g *v y l) *s y j) = (\<Sum>j\<in>K. cinner (y j) (h l *s y l) *s y j)" by (intro sum.cong) simp_all
  hence "spectral K y g *v y l = h l *s y l" using K unfolding basis_on_def by simp
  thus "spectral K y g *v y l = spectral K' y h *v y l" unfolding spectral_on_basis[OF K' l] .
qed

lemma spectral_scalar:
  assumes K: "basis_on K y" and s: "spectral K y g = mscale c (mat 1)" and j: "j \<in> K"
  shows "g j = c"
proof -
  have eq: "g j *s y j = c *s y j" using spectral_on_basis[OF K j, of g] unfolding s mscale_vector matrix_vector_mul_lid by (rule sym)
  have "cinner (y j) (y j) = 1" using K j unfolding basis_on_def by simp
  moreover have "cinner (y j) (g j *s y j) = cinner (y j) (c *s y j)" unfolding eq ..
  ultimately show ?thesis unfolding cinner_scale_right by simp
qed

text \<open>All $x_k$ are vectors $e_i$ of an orthonormal basis. We write \<open>fibre a i\<close> for the set of $k$ with $x_k=e_i$.\<close>

definition fibre :: "('k \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> 'k set" where "fibre a i = {k. a k = i}"

text \<open>Two indices are linked if some matrix that is not a multiple of $I$ is diagonal in both bases.\<close>

definition linked :: "('d \<Rightarrow> 'k set) \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> bool" where
  "linked K y i p \<longleftrightarrow> (\<exists>B. diagonal_on (K i) y B \<and> diagonal_on (K p) y B \<and> (\<forall>c. B \<noteq> mscale c (mat 1)))"

lemma isolated_basis:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "cinner e e = 1"
    and K: "\<And>k. k \<in> K \<Longrightarrow> X k = e" "\<And>k. k \<notin> K \<Longrightarrow> cinner e (X k) = 0"
  shows "basis_on K Y"
  unfolding basis_on_def
proof (intro conjI ballI allI)
  note R = zero_limit_relations[OF Z d]
  show "finite K" by (rule finite)
  show "cinner (Y j) (Y k) = (if j = k then 1 else 0)" if jk: "j \<in> K" "k \<in> K" for j k
  proof (cases "j = k")
    case False
    have "cinner (X k) (X j) * cinner (Y j) (Y k) = 0" by (rule R(4)) (use False in simp)
    thus ?thesis using False by (simp add: K(1) jk e)
  qed (simp add: R)
  show "(\<Sum>k\<in>K. cinner (Y k) v *s Y k) = v" for v
  proof -
    have "(\<Sum>m\<in>UNIV. (cinner e (X m) * cinner (X m) e * cinner (Y m) v) *s Y m) = (\<Sum>m\<in>UNIV. if m \<in> K then cinner (Y m) v *s Y m else 0)"
      by (intro sum.cong refl) (simp add: K e)
    thus ?thesis unfolding zero_limit_vector[OF Z] e by (simp add: sum.If_cases)
  qed
qed

lemma nonempty_basis: "basis_on K y \<Longrightarrow> K \<noteq> {}" for y :: "'k \<Rightarrow> complex ^ 'd::finite"
proof
  assume "basis_on K y" "K = {}"
  hence "axis undefined 1 = (0 :: complex ^ 'd)" unfolding basis_on_def by (metis sum.empty)
  thus False by (simp add: axis_eq_0_iff)
qed

lemma tau_ratio:
  assumes t: "t \<longlonglongrightarrow> 0" and D: "D > 0" and th: "(\<lambda>n. complex_of_real (t n / s n)) \<longlonglongrightarrow> \<theta>"
  shows "(\<lambda>n. complex_of_real (tau D (t n)) / of_real (s n)) \<longlonglongrightarrow> \<theta> / of_real D"
proof -
  have "(\<lambda>n. complex_of_real (t n / s n) / of_real (D + t n)) \<longlonglongrightarrow> \<theta> / of_real (D + 0)" using D by (intro tendsto_divide th tendsto_of_real tendsto_add tendsto_const t) simp
  thus ?thesis unfolding tau_def by (simp add: field_simps)
qed

lemma product_ratio:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and jl: "j \<noteq> l" and th: "(\<lambda>n. complex_of_real (t n / s n)) \<longlonglongrightarrow> \<theta>"
    and al: "(\<lambda>n. cinner (x n j) (x n l) / of_real (s n)) \<longlonglongrightarrow> \<alpha>"
  shows "\<alpha> * cinner (Y l) (Y j) = \<theta> / of_nat CARD('d)"
proof -
  note D = zero_limitD[OF Z]
  have "(\<lambda>n. cinner (x n j) (x n l) / of_real (s n) * cinner (y n l) (y n j)) \<longlonglongrightarrow> \<alpha> * cinner (Y l) (Y j)" by (intro tendsto_mult al tendsto_cinner D)
  moreover have "cinner (x n j) (x n l) / of_real (s n) * cinner (y n l) (y n j) = complex_of_real (tau CARD('d) (t n)) / of_real (s n)" for n
    unfolding normal_decompositionD(4)[OF D(1) jl, of n, symmetric] by simp
  ultimately have "(\<lambda>n. complex_of_real (tau CARD('d) (t n)) / of_real (s n)) \<longlonglongrightarrow> \<alpha> * cinner (Y l) (Y j)" by (simp only:)
  from LIMSEQ_unique[OF this tau_ratio[OF D(5) _ th]] show ?thesis by simp
qed

text \<open>If $a=o(s)$ fails for a pair of indices that is not linked, then $t$ is not $o(s)$.\<close>

lemma not_linked_zero:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on (K i) y" "basis_on (K p) y" and n: "\<not> linked K y i p"
    and GR: "\<And>j l. j \<in> K i \<Longrightarrow> l \<in> K p \<Longrightarrow> \<alpha> j l = G j + R l" and z: "\<And>j l. j \<in> K i \<Longrightarrow> l \<in> K p \<Longrightarrow> \<alpha> j l * cinner (y l) (y j) = 0"
    and jl: "j \<in> K i" "l \<in> K p"
  shows "\<alpha> j l = 0"
proof -
  have eq: "spectral (K i) y G = spectral (K p) y (\<lambda>l. - R l)"
  proof (rule same_spectral[OF K])
    fix j l assume a: "j \<in> K i" "l \<in> K p" "cinner (y j) (y l) \<noteq> 0"
    hence "cinner (y l) (y j) \<noteq> 0" using cinner_zero_flip by blast
    thus "G j = - R l" using z[OF a(1,2)] GR[OF a(1,2)] by (simp add: eq_neg_iff_add_eq_0)
  qed
  have "diagonal_on (K p) y (spectral (K i) y G)" unfolding eq by (rule spectral_diagonal[OF K(2)])
  then obtain c where c: "spectral (K i) y G = mscale c (mat 1)" using n spectral_diagonal[OF K(1), of G] unfolding linked_def by blast
  have "G j = c" by (rule spectral_scalar[OF K(1) c jl(1)])
  moreover have "- R l = c" by (rule spectral_scalar[OF K(2) c[unfolded eq] jl(2)])
  ultimately show ?thesis unfolding GR[OF jl] by (metis add.left_inverse)
qed

theorem cut_relation:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = e (a k)" and cut: "\<And>i p. i \<in> C \<Longrightarrow> p \<notin> C \<Longrightarrow> \<not> linked (fibre a) Y i p" and ip: "(i \<in> C) \<noteq> (p \<in> C)"
  shows "\<exists>c. tied (fibre a i) (fibre a p) Y (e p) (e i) c \<and> c \<noteq> 1" "\<exists>c. tied (fibre a p) (fibre a i) Y (e p) (e i) c"
proof -
  note D = zero_limitD[OF Z]
  have B: "basis_on (fibre a i) Y" for i by (rule isolated_basis[OF Z d, of "e i"]) (simp_all add: fibre_def e X)
  have ub: "unbiased_to (fibre a i) Y (e p)" for i p
  proof -
    obtain k where k: "a k = p" using nonempty_basis[OF B, of p] unfolding fibre_def by blast
    show ?thesis unfolding unbiased_to_def using zero_limit_relations(5)[OF Z d, of k] by (simp add: X k cmod_cinner_commute[of "Y _"])
  qed
  have sym: "\<not> linked (fibre a) Y i p" if "(i \<in> C) \<noteq> (p \<in> C)" for i p using cut that unfolding linked_def by blast
  define P where "P = {jl. (a (fst jl) \<in> C) \<noteq> (a (snd jl) \<in> C)}"
  define s where "s n = \<bar>t n\<bar> + (\<Sum>jl\<in>P. cmod (cinner (x n (fst jl)) (x n (snd jl))))" for n
  have s0: "0 < s n" for n unfolding s_def using D(2)[of n] by (intro add_pos_nonneg sum_nonneg) simp_all
  define F where "F n jl = (if jl \<in> P then cinner (x n (fst jl)) (x n (snd jl)) / complex_of_real (s n) else 0)" for n jl
  define T where "T n jl = complex_of_real (t n / s n)" for n and jl :: "('d \<times> 'd) \<times> ('d \<times> 'd)"
  have le: "cmod (cinner (x n (fst jl)) (x n (snd jl))) \<le> s n" if "jl \<in> P" for n jl
    unfolding s_def using member_le_sum[OF that, of "\<lambda>jl. cmod (cinner (x n (fst jl)) (x n (snd jl)))"] by simp
  have F1: "norm (F n jl) \<le> 1" for n jl unfolding F_def using le[of jl n] s0[of n] by (simp add: norm_divide)
  have "\<bar>t n\<bar> \<le> s n" for n unfolding s_def by (simp add: sum_nonneg)
  hence T1: "norm (T n jl) \<le> 1" for n jl unfolding T_def using s0[of n] by (simp add: norm_divide)
  obtain r \<alpha>0 \<theta>0 where r: "strict_mono r" and Fl: "\<And>jl. (\<lambda>n. F (r n) jl) \<longlonglongrightarrow> \<alpha>0 jl" and Tl: "\<And>jl. (\<lambda>n. T (r n) jl) \<longlonglongrightarrow> \<theta>0 jl"
    using convergent_subsequences[of F 1 T, OF F1 T1] by blast
  define \<theta> where "\<theta> = \<theta>0 undefined"
  have th: "(\<lambda>n. complex_of_real (t (r n) / s (r n))) \<longlonglongrightarrow> \<theta>" using Tl[of undefined] unfolding T_def \<theta>_def .
  define \<alpha> where "\<alpha> j l = \<alpha>0 (j, l)" for j l
  have al: "(\<lambda>n. cinner (x (r n) j) (x (r n) l) / complex_of_real (s (r n))) \<longlonglongrightarrow> \<alpha> j l" if "(a j \<in> C) \<noteq> (a l \<in> C)" for j l
    using Fl[of "(j, l)"] that unfolding F_def \<alpha>_def P_def by simp
  note Zr = zero_limit_subsequence[OF Z r]
  note Dr = zero_limitD[OF Zr]
  have clusters: "\<exists>G R. (\<forall>j\<in>fibre a i. \<forall>l\<in>fibre a p. \<alpha> j l = G j + R l) \<and>
      (\<forall>w. spectral (fibre a i) Y (\<lambda>k. cnj (G k)) *v w + spectral (fibre a p) Y (\<lambda>k. cnj (R k)) *v w = (\<theta> * cinner (e p) w) *s e i)"
    if ip: "(i \<in> C) \<noteq> (p \<in> C)" for i p
  proof (rule two_clusters[OF Zr d B _ B _ _ _ _ th])
    fix j l k assume j: "j \<in> fibre a i" and l: "l \<in> fibre a p" and k: "k \<notin> fibre a i" "k \<notin> fibre a p"
    show "(\<lambda>n. cinner (x (r n) j) (x (r n) k) * cinner (x (r n) k) (x (r n) l) / complex_of_real (s (r n))) \<longlonglongrightarrow> 0"
    proof (cases "(a k \<in> C) = (i \<in> C)")
      case True
      have "(\<lambda>n. cinner (x (r n) j) (x (r n) k) * (cinner (x (r n) k) (x (r n) l) / complex_of_real (s (r n)))) \<longlonglongrightarrow> cinner (X j) (X k) * \<alpha> k l"
        by (intro tendsto_mult tendsto_cinner Dr al) (use True ip l in \<open>simp add: fibre_def\<close>)
      thus ?thesis using j k by (simp add: X e fibre_def)
    next
      case False
      have "(\<lambda>n. cinner (x (r n) j) (x (r n) k) / complex_of_real (s (r n)) * cinner (x (r n) k) (x (r n) l)) \<longlonglongrightarrow> \<alpha> j k * cinner (X k) (X l)"
        by (intro tendsto_mult tendsto_cinner Dr al) (use False ip j in \<open>auto simp: fibre_def\<close>)
      thus ?thesis using l k by (simp add: X e fibre_def)
    qed
  next
    show "(\<lambda>n. cinner (x (r n) j) (x (r n) l) / complex_of_real (s (r n))) \<longlonglongrightarrow> \<alpha> j l" if "j \<in> fibre a i" "l \<in> fibre a p" for j l
      by (rule al) (use that ip in \<open>simp add: fibre_def\<close>)
  qed (use ip in \<open>auto simp: fibre_def X e\<close>)
  have \<theta>0: "\<theta> \<noteq> 0"
  proof
    assume \<theta>: "\<theta> = 0"
    have zero: "\<alpha> j l = 0" if jl: "(a j \<in> C) \<noteq> (a l \<in> C)" for j l
    proof -
      obtain G R where GR: "\<forall>j'\<in>fibre a (a j). \<forall>l'\<in>fibre a (a l). \<alpha> j' l' = G j' + R l'" using clusters[OF jl] by blast
      show ?thesis
      proof (rule not_linked_zero[of "fibre a" "a j" Y "a l" \<alpha> G R, OF B B sym[OF jl]])
        show "\<alpha> j' l' * cinner (Y l') (Y j') = 0" if m: "j' \<in> fibre a (a j)" "l' \<in> fibre a (a l)" for j' l'
        proof -
          have "j' \<noteq> l'" using m jl by (auto simp: fibre_def)
          moreover have "(a j' \<in> C) \<noteq> (a l' \<in> C)" using m jl by (simp add: fibre_def)
          ultimately show ?thesis using product_ratio[OF Zr _ th al, of j' l'] \<theta> by simp
        qed
        show "\<alpha> j' l' = G j' + R l'" if "j' \<in> fibre a (a j)" "l' \<in> fibre a (a l)" for j' l' using GR that by blast
      qed (simp_all add: fibre_def)
    qed
    have "(\<lambda>n. cmod (T (r n) undefined) + (\<Sum>jl\<in>P. cmod (F (r n) jl))) \<longlonglongrightarrow> cmod \<theta> + (\<Sum>jl\<in>P. cmod (\<alpha>0 jl))"
      unfolding \<theta>_def by (intro tendsto_intros Fl Tl)
    moreover have "cmod (T n undefined) + (\<Sum>jl\<in>P. cmod (F n jl)) = 1" for n
    proof -
      have "(\<Sum>jl\<in>P. cmod (F n jl)) = (\<Sum>jl\<in>P. cmod (cinner (x n (fst jl)) (x n (snd jl)))) / s n"
        unfolding sum_divide_distrib using s0[of n] by (intro sum.cong refl) (simp add: F_def norm_divide)
      moreover have "cmod (T n undefined) = \<bar>t n\<bar> / s n" unfolding T_def using s0[of n] by (simp add: norm_divide)
      ultimately have "cmod (T n undefined) + (\<Sum>jl\<in>P. cmod (F n jl)) = (\<bar>t n\<bar> + (\<Sum>jl\<in>P. cmod (cinner (x n (fst jl)) (x n (snd jl))))) / s n" by (simp only: add_divide_distrib)
      thus ?thesis unfolding s_def[symmetric] using s0[of n] by simp
    qed
    moreover have "(\<Sum>jl\<in>P. cmod (\<alpha>0 jl)) = 0"
    proof (rule sum.neutral, rule ballI)
      fix jl assume "jl \<in> P"
      hence "\<alpha> (fst jl) (snd jl) = 0" by (intro zero) (simp add: P_def)
      thus "cmod (\<alpha>0 jl) = 0" by (simp add: \<alpha>_def)
    qed
    ultimately have "(\<lambda>n. 1 :: real) \<longlonglongrightarrow> 0" using \<theta> by simp
    thus False by (simp add: LIMSEQ_const_iff)
  qed
  obtain G R where GR: "\<And>w. spectral (fibre a i) Y (\<lambda>k. cnj (G k)) *v w + spectral (fibre a p) Y (\<lambda>k. cnj (R k)) *v w = (\<theta> * cinner (e p) w) *s e i"
    using clusters[OF ip] by blast
  define M where "M = mscale (1 / \<theta>) (spectral (fibre a i) Y (\<lambda>k. cnj (G k)))"
  define M' where "M' = mscale (1 / \<theta>) (spectral (fibre a p) Y (\<lambda>k. cnj (R k)))"
  have sc: "diagonal_on L Y (mscale c B)" if "diagonal_on L Y B" for L c B
    using that unfolding diagonal_on_def mscale_vector by (metis vec.scale_scale)
  have M: "diagonal_on (fibre a i) Y M" "diagonal_on (fibre a p) Y M'" unfolding M_def M'_def by (intro sc spectral_diagonal B)+
  have sum: "M *v w + M' *v w = cinner (e p) w *s e i" for w
  proof -
    have "M *v w + M' *v w = (1 / \<theta>) *s (spectral (fibre a i) Y (\<lambda>k. cnj (G k)) *v w + spectral (fibre a p) Y (\<lambda>k. cnj (R k)) *v w)"
      unfolding M_def M'_def mscale_vector vec.scale_right_distrib ..
    thus ?thesis unfolding GR using \<theta>0 by (simp add: vec.scale_scale)
  qed
  have ne: "cinner (e p) (e i) = 0" using ip e by auto
  show "\<exists>c. tied (fibre a i) (fibre a p) Y (e p) (e i) c \<and> c \<noteq> 1"
    using tied_if_sum[OF B ub B ub _ _ ne M sum] e unfolding tied_def by auto
  show "\<exists>c. tied (fibre a p) (fibre a i) Y (e p) (e i) c"
    using tied_if_sum[OF B ub B ub _ _ ne M(2,1)] sum e by (simp add: add.commute)
qed

end

theory Excluded_Limits
  imports One_Basis_Limits
begin

section \<open>Limits that do not occur\<close>

text \<open>No two bases share a vector that is orthogonal to a vector of the other. Then no two indices are linked and all pairs are tied.\<close>

lemma unlinked_if_nonzero:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on (K i) y" "basis_on (K p) y" and nz: "\<And>j l. j \<in> K i \<Longrightarrow> l \<in> K p \<Longrightarrow> cinner (y j) (y l) \<noteq> 0"
  shows "\<not> linked K y i p"
proof
  assume "linked K y i p"
  then obtain B where B: "diagonal_on (K i) y B" "diagonal_on (K p) y B" "\<And>c. B \<noteq> mscale c (mat 1)" unfolding linked_def by blast
  obtain g where g: "B = spectral (K i) y g" by (rule diagonal_spectral[OF K(1) B(1)])
  obtain h where h: "B = spectral (K p) y h" by (rule diagonal_spectral[OF K(2) B(2)])
  obtain l where l: "l \<in> K p" using nonempty_basis[OF K(2)] by blast
  have "g j = h l" if j: "j \<in> K i" for j
  proof -
    have "cinner (y j) (B *v y l) = g j * cinner (y j) (y l)" unfolding g by (rule spectral_coordinate[OF K(1) j])
    moreover have "B *v y l = h l *s y l" unfolding h by (rule spectral_on_basis[OF K(2) l])
    ultimately show ?thesis using nz[OF j l] by (simp add: cinner_scale_right)
  qed
  hence "B = mscale (h l) (mat 1)" by (intro equal_on_basis[OF K(1)]) (simp add: g spectral_on_basis[OF K(1)] mscale_vector)
  thus False using B(3) by blast
qed

lemma limit_basis_facts:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = e (a k)"
  shows "basis_on (fibre a i) Y" "unbiased_to (fibre a i) Y (e p)"
proof -
  have B: "basis_on (fibre a i) Y" for i by (rule isolated_basis[OF Z d, of "e i"]) (simp_all add: fibre_def e X)
  show "basis_on (fibre a i) Y" by (rule B)
  obtain k where k: "a k = p" using nonempty_basis[OF B, of p] unfolding fibre_def by blast
  show "unbiased_to (fibre a i) Y (e p)" unfolding unbiased_to_def using zero_limit_relations(5)[OF Z d, of k] by (simp add: X k cmod_cinner_commute[of "Y _"])
qed

theorem overlaps_nonzero_impossible:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "4 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = e (a k)" and nz: "\<And>j l. a j \<noteq> a l \<Longrightarrow> cinner (Y j) (Y l) \<noteq> 0"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  note B = limit_basis_facts[OF Z d2 e X]
  have un: "\<not> linked (fibre a) Y i p" if "i \<noteq> p" for i p
    by (rule unlinked_if_nonzero[OF B(1) B(1)]) (use nz that in \<open>auto simp: fibre_def\<close>)
  show False
  proof (rule not_all_tied[OF d B(1) B(2) e])
    fix i q :: 'd assume iq: "i \<noteq> q"
    show "\<exists>c. tied (fibre a i) (fibre a q) Y (e i) (e q) c"
      by (rule cut_relation(2)[OF Z d2 e X, of "{i}"]) (use un iq in auto)
  qed
qed

text \<open>If two bases contain orthogonal vectors, the largest overlap $A$ dominates $t$, and the matrices $e_i\mapsto e_p$ agree
for a pair $(i,p)$ that attains $A$.\<close>

lemma largest_overlap:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = e (a k)" and jl: "a j \<noteq> a l" "cinner (Y j) (Y l) = 0"
  shows "\<exists>i p. i \<noteq> p \<and> linked (fibre a) Y i p \<and> mover (fibre a i) Y (e i) (e p) = mover (fibre a p) Y (e i) (e p)"
proof -
  note D = zero_limitD[OF Z] and B = limit_basis_facts[OF Z d e X] and rel = zero_limit_relations[OF Z d]
  define P where "P = {jl. a (fst jl) \<noteq> a (snd jl)}"
  define A where "A n = (\<Sum>jl\<in>P. cmod (cinner (x n (fst jl)) (x n (snd jl))))" for n
  have jlP: "(j, l) \<in> P" using jl by (simp add: P_def)
  have le: "cmod (cinner (x n j) (x n l)) \<le> A n" if "a j \<noteq> a l" for n j l
    unfolding A_def using member_le_sum[of "(j, l)" P "\<lambda>jl. cmod (cinner (x n (fst jl)) (x n (snd jl)))"] that by (simp add: P_def)
  have dt: "0 < real CARD('d) + t n" for n by (rule parameter_bounds(1)[OF D(3,4)]) (use d in simp)
  have \<tau>0: "tau CARD('d) (t n) \<noteq> 0" for n unfolding tau_def using D(2)[of n] dt[of n] by simp
  have prod: "cmod (cinner (x n j) (x n l)) * cmod (cinner (y n l) (y n j)) = \<bar>tau CARD('d) (t n)\<bar>" if "j \<noteq> l" for n j l
    using arg_cong[OF normal_decompositionD(4)[OF D(1) that], of cmod] by (simp add: norm_mult)
  have jl': "j \<noteq> l" using jl by auto
  have A0: "0 < A n" for n
  proof -
    have "cmod (cinner (x n j) (x n l)) \<noteq> 0" using prod[OF jl', of n] \<tau>0[of n] by auto
    hence "0 < cmod (cinner (x n j) (x n l))" by simp
    thus ?thesis using le[OF jl(1), of n] by linarith
  qed
  have tA: "(\<lambda>n. complex_of_real (t n / A n)) \<longlonglongrightarrow> 0"
  proof -
    have b0: "(\<lambda>n. (real CARD('d) + t n) * cmod (cinner (y n l) (y n j))) \<longlonglongrightarrow> (real CARD('d) + 0) * cmod (cinner (Y l) (Y j))"
      by (intro tendsto_mult tendsto_add tendsto_const tendsto_norm tendsto_cinner D)
    have "norm (t n / A n) \<le> (real CARD('d) + t n) * cmod (cinner (y n l) (y n j))" for n
    proof -
      have "\<bar>t n\<bar> = (real CARD('d) + t n) * \<bar>tau CARD('d) (t n)\<bar>" unfolding tau_def using dt[of n] by (simp add: abs_mult)
      also have "\<dots> \<le> (real CARD('d) + t n) * (A n * cmod (cinner (y n l) (y n j)))"
        unfolding prod[OF jl', symmetric] using dt[of n] le[OF jl(1), of n] by (intro mult_left_mono mult_right_mono) simp_all
      finally show ?thesis using A0[of n] by (simp add: field_simps)
    qed
    hence "(\<lambda>n. t n / A n) \<longlonglongrightarrow> 0" using b0 cinner_zero_flip[OF jl(2)] by (intro Lim_null_comparison[OF _ b0[unfolded cinner_zero_flip[OF jl(2)] norm_zero mult_zero_right]]) simp
    from tendsto_of_real[OF this, where 'a = complex] show ?thesis by simp
  qed
  define F where "F n jl = (if jl \<in> P then cinner (x n (fst jl)) (x n (snd jl)) / complex_of_real (A n) else 0)" for n jl
  have F1: "norm (F n jl) \<le> 1" for n jl
    unfolding F_def using le[of "fst jl" "snd jl" n] A0[of n] by (simp add: norm_divide P_def)
  obtain r \<alpha>0 where r: "strict_mono r" and Fl: "\<And>jl. (\<lambda>n. F (r n) jl) \<longlonglongrightarrow> \<alpha>0 jl"
    using convergent_subsequences[of F 1 F, OF F1 F1] by blast
  define \<alpha> where "\<alpha> j l = \<alpha>0 (j, l)" for j l
  have al: "(\<lambda>n. cinner (x (r n) j) (x (r n) l) / complex_of_real (A (r n))) \<longlonglongrightarrow> \<alpha> j l" if "a j \<noteq> a l" for j l
    using Fl[of "(j, l)"] that unfolding F_def \<alpha>_def P_def by simp
  note Zr = zero_limit_subsequence[OF Z r] and th = subsequence_limit[OF tA r]
  note Dr = zero_limitD[OF Zr]
  have edge: "\<alpha> j l * cinner (Y l) (Y j) = 0" if "a j \<noteq> a l" for j l using product_ratio[OF Zr _ th al[OF that]] that by auto
  have "\<exists>jl\<in>P. \<alpha>0 jl \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "(\<Sum>jl\<in>P. cmod (\<alpha>0 jl)) = 0" by simp
    moreover have "(\<lambda>n. \<Sum>jl\<in>P. cmod (F (r n) jl)) \<longlonglongrightarrow> (\<Sum>jl\<in>P. cmod (\<alpha>0 jl))" by (intro tendsto_intros Fl)
    moreover have "(\<Sum>jl\<in>P. cmod (F n jl)) = 1" for n
    proof -
      have "(\<Sum>jl\<in>P. cmod (F n jl)) = (\<Sum>jl\<in>P. cmod (cinner (x n (fst jl)) (x n (snd jl))) / A n)"
        using A0[of n] by (intro sum.cong refl) (simp add: F_def norm_divide)
      hence "(\<Sum>jl\<in>P. cmod (F n jl)) = A n / A n" unfolding sum_divide_distrib[symmetric] A_def[symmetric] .
      thus ?thesis using A0[of n] by simp
    qed
    ultimately have "(\<lambda>n. 1 :: real) \<longlonglongrightarrow> 0" by simp
    thus False by (simp add: LIMSEQ_const_iff)
  qed
  then obtain j0 l0 where jl0: "a j0 \<noteq> a l0" "\<alpha> j0 l0 \<noteq> 0" unfolding P_def \<alpha>_def by auto
  define i p where "i = a j0" and "p = a l0"
  have ip: "i \<noteq> p" and m0: "j0 \<in> fibre a i" "l0 \<in> fibre a p" using jl0 by (simp_all add: i_def p_def fibre_def)
  have "\<exists>G R. (\<forall>j\<in>fibre a i. \<forall>l\<in>fibre a p. \<alpha> j l = G j + R l) \<and>
      (\<forall>w. spectral (fibre a i) Y (\<lambda>k. cnj (G k)) *v w + spectral (fibre a p) Y (\<lambda>k. cnj (R k)) *v w = (0 * cinner (e p) w) *s e i)"
  proof (rule two_clusters[OF Zr d B(1) _ B(1) _ _ _ _ th])
    fix j l k assume j: "j \<in> fibre a i" and l: "l \<in> fibre a p" and k: "k \<notin> fibre a i" "k \<notin> fibre a p"
    have "(\<lambda>n. cinner (x (r n) j) (x (r n) k) / complex_of_real (A (r n)) * cinner (x (r n) k) (x (r n) l)) \<longlonglongrightarrow> \<alpha> j k * cinner (X k) (X l)"
      by (intro tendsto_mult tendsto_cinner Dr al) (use j k in \<open>auto simp: fibre_def\<close>)
    thus "(\<lambda>n. cinner (x (r n) j) (x (r n) k) * cinner (x (r n) k) (x (r n) l) / complex_of_real (A (r n))) \<longlonglongrightarrow> 0"
      using l k by (simp add: X e fibre_def)
  next
    show "(\<lambda>n. cinner (x (r n) j) (x (r n) l) / complex_of_real (A (r n))) \<longlonglongrightarrow> \<alpha> j l" if "j \<in> fibre a i" "l \<in> fibre a p" for j l
      by (rule al) (use that ip in \<open>simp add: fibre_def\<close>)
  qed (use ip in \<open>auto simp: fibre_def X e\<close>)
  then obtain G R where GR: "\<And>j l. j \<in> fibre a i \<Longrightarrow> l \<in> fibre a p \<Longrightarrow> \<alpha> j l = G j + R l" by blast
  have ed: "\<alpha> j l * cinner (Y l) (Y j) = 0" if "j \<in> fibre a i" "l \<in> fibre a p" for j l by (rule edge) (use that ip in \<open>simp add: fibre_def\<close>)
  have link: "linked (fibre a) Y i p" using not_linked_zero[OF B(1) B(1) _ GR ed m0] jl0(2) by blast
  define \<omega> where "\<omega> j = cinner (Y j) (e p) / cinner (Y j) (e i)" for j
  define \<eta> where "\<eta> l = cinner (Y l) (e p) / cinner (Y l) (e i)" for l
  have dir: "\<omega> j * \<eta> l * of_real ((cmod (\<alpha> j l))\<^sup>2) = (\<alpha> j l)\<^sup>2" if m: "j \<in> fibre a i" "l \<in> fibre a p" for j l
  proof -
    have Xj: "X j = e i" "X l = e p" using m by (simp_all add: X fibre_def)
    have njl: "j \<noteq> l" using m ip by (auto simp: fibre_def)
    let ?C = "\<lambda>n. cinner (x (r n) j) (y (r n) l) * cinner (y (r n) j) (x (r n) l)" and ?f = "\<lambda>n. cinner (x (r n) j) (x (r n) l) / complex_of_real (A (r n))"
    have C: "?C \<longlonglongrightarrow> cinner (e i) (Y l) * cinner (Y j) (e p)" unfolding Xj[symmetric] by (intro tendsto_mult tendsto_cinner Dr)
    have f: "?f \<longlonglongrightarrow> \<alpha> j l" by (rule al) (use m ip in \<open>simp add: fibre_def\<close>)
    have eq: "(?f n)\<^sup>2 * of_real (cmod (?C n)) = of_real ((cmod (?f n))\<^sup>2) * ?C n" for n
    proof -
      have "\<exists>\<rho> > 0. (cinner (x (r n) j) (x (r n) l))\<^sup>2 = of_real \<rho> * ?C n" by (rule equiangular_tight_frame(4)[OF Dr(1-4) d njl])
      then obtain \<rho> where \<rho>: "\<rho> > 0" "(cinner (x (r n) j) (x (r n) l))\<^sup>2 = of_real \<rho> * ?C n" by blast
      have "\<rho> / (A (r n))\<^sup>2 > 0" using \<rho>(1) A0[of "r n"] by simp
      moreover have "(?f n)\<^sup>2 = of_real (\<rho> / (A (r n))\<^sup>2) * ?C n" unfolding power_divide \<rho>(2) by simp
      ultimately show ?thesis by (rule positive_multiple)
    qed
    let ?q = "cinner (e i) (Y l) * cinner (Y j) (e p)"
    have "(\<lambda>n. (?f n)\<^sup>2 * of_real (cmod (?C n))) \<longlonglongrightarrow> (\<alpha> j l)\<^sup>2 * of_real (cmod ?q)" by (intro tendsto_intros f C)
    moreover have "(\<lambda>n. of_real ((cmod (?f n))\<^sup>2) * ?C n) \<longlonglongrightarrow> of_real ((cmod (\<alpha> j l))\<^sup>2) * ?q" by (intro tendsto_intros f C)
    ultimately have lim: "(\<alpha> j l)\<^sup>2 * of_real (cmod ?q) = of_real ((cmod (\<alpha> j l))\<^sup>2) * ?q" unfolding eq by (rule LIMSEQ_unique)
    let ?k = "1 / sqrt CARD('d)"
    have yx: "cinner (Y j) (e i) = of_real ?k" "cinner (Y l) (e p) = of_real ?k" using rel(3)[of j] rel(3)[of l] unfolding Xj by simp_all
    have sq: "(cmod (cinner (e i) (Y l)))\<^sup>2 = 1 / CARD('d)" "(cmod (cinner (e p) (Y j)))\<^sup>2 = 1 / CARD('d)" using rel(5)[of j l] rel(5)[of l j] unfolding Xj by simp_all
    have cm: "cmod (cinner (e i) (Y l)) = ?k" "cmod (cinner (Y j) (e p)) = ?k"
      using sq real_sqrt_unique[OF _ norm_ge_zero] unfolding cmod_cinner_commute[of "Y j" "e p"] by (metis real_sqrt_divide real_sqrt_one)+
    have q: "cmod ?q = ?k * ?k" unfolding norm_mult cm ..
    have k0: "complex_of_real ?k \<noteq> 0" by simp
    have \<eta>: "\<eta> l = cinner (e i) (Y l) / of_real ?k"
    proof -
      have "cinner (Y l) (e i) * cinner (e i) (Y l) = of_real ?k * of_real ?k" unfolding of_real_mult[symmetric] cinner_mult_flip cmod_cinner_commute[of "Y l"] sq by simp
      moreover have "cinner (Y l) (e i) \<noteq> 0" using cm(1) cinner_zero_flip[of "Y l" "e i"] by auto
      moreover have "k / u = v / k" if "u * v = k * k" "u \<noteq> 0" "k \<noteq> 0" for u v k :: complex using that by (simp add: field_simps)
      ultimately show ?thesis unfolding \<eta>_def yx using k0 by blast
    qed
    have "\<omega> j * \<eta> l * of_real (?k * ?k) = ?q" unfolding \<eta> \<omega>_def yx of_real_mult using k0 by (simp add: field_simps)
    hence "of_real ((cmod (\<alpha> j l))\<^sup>2) * (\<omega> j * \<eta> l * of_real (?k * ?k)) = (\<alpha> j l)\<^sup>2 * of_real (?k * ?k)" using lim unfolding q by simp
    hence "(\<omega> j * \<eta> l * of_real ((cmod (\<alpha> j l))\<^sup>2)) * of_real (?k * ?k) = (\<alpha> j l)\<^sup>2 * of_real (?k * ?k)" by (simp only: mult_ac)
    moreover have "complex_of_real (?k * ?k) \<noteq> 0" by simp
    ultimately show ?thesis using mult_right_cancel by blast
  qed
  have \<eta>0: "\<eta> l \<noteq> 0" if "l \<in> fibre a p" for l
    unfolding \<eta>_def using unbiased_nonzero[OF B(2) that, of i] unbiased_nonzero[OF B(2) that, of p] by simp
  have nb1: "\<exists>j\<in>fibre a i. cinner (Y j) (Y l) \<noteq> 0" for l
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "(\<Sum>k\<in>fibre a i. cinner (Y k) (Y l) *s Y k) = 0" by simp
    hence "Y l = 0" using B(1)[of i] unfolding basis_on_def by simp
    thus False using rel(2)[of l] by simp
  qed
  have nb2: "\<exists>l\<in>fibre a p. cinner (Y j) (Y l) \<noteq> 0" for j
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "(\<Sum>k\<in>fibre a p. cinner (Y k) (Y j) *s Y k) = 0" by (intro sum.neutral) (use cinner_zero_flip in force)
    hence "Y j = 0" using B(1)[of p] unfolding basis_on_def by simp
    thus False using rel(2)[of j] by simp
  qed
  have GRe: "G j = - R l" if "j \<in> fibre a i" "l \<in> fibre a p" "cinner (Y j) (Y l) \<noteq> 0" for j l
    using ed[OF that(1,2)] GR[OF that(1,2)] that(3) cinner_zero_flip[of "Y l" "Y j"] by (auto simp: eq_neg_iff_add_eq_0)
  have same: "\<omega> j = \<omega> j'" if j: "j \<in> fibre a i" "j' \<in> fibre a i" and l: "l \<in> fibre a p" and ov: "cinner (Y j) (Y l) \<noteq> 0" "cinner (Y j') (Y l) \<noteq> 0" for j j' l
  proof -
    have g: "G j = G j'" using GRe[OF j(1) l ov(1)] GRe[OF j(2) l ov(2)] by simp
    have "\<exists>l'\<in>fibre a p. G j + R l' \<noteq> 0"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      hence R: "R l' = - G j" if "l' \<in> fibre a p" for l' using that by (simp add: eq_neg_iff_add_eq_0 add.commute)
      obtain l'' where l'': "l'' \<in> fibre a p" "cinner (Y j0) (Y l'') \<noteq> 0" using nb2 by blast
      have "G j0 = G j" using GRe[OF m0(1) l''] R[OF l''(1)] by simp
      hence "\<alpha> j0 l0 = 0" using GR[OF m0] R[OF m0(2)] by simp
      thus False using jl0 by simp
    qed
    then obtain l' where l': "l' \<in> fibre a p" "G j + R l' \<noteq> 0" by blast
    have al': "\<alpha> j l' \<noteq> 0" "\<alpha> j' l' = \<alpha> j l'" using GR[OF j(1) l'(1)] GR[OF j(2) l'(1)] g l'(2) by simp_all
    have "\<omega> j * \<eta> l' * of_real ((cmod (\<alpha> j l'))\<^sup>2) = \<omega> j' * \<eta> l' * of_real ((cmod (\<alpha> j l'))\<^sup>2)"
      using dir[OF j(1) l'(1)] dir[OF j(2) l'(1)] unfolding al'(2) by simp
    thus ?thesis using al'(1) \<eta>0[OF l'(1)] by simp
  qed
  define h where "h l = \<omega> (SOME j. j \<in> fibre a i \<and> cinner (Y j) (Y l) \<noteq> 0)" for l
  have W: "mover (fibre a i) Y (e i) (e p) = spectral (fibre a p) Y h"
    unfolding mover_def \<omega>_def[symmetric]
  proof (rule same_spectral[OF B(1) B(1)])
    fix j l assume j: "j \<in> fibre a i" and l: "l \<in> fibre a p" and ov: "cinner (Y j) (Y l) \<noteq> 0"
    have "(SOME j. j \<in> fibre a i \<and> cinner (Y j) (Y l) \<noteq> 0) \<in> fibre a i \<and> cinner (Y (SOME j. j \<in> fibre a i \<and> cinner (Y j) (Y l) \<noteq> 0)) (Y l) \<noteq> 0"
      by (rule someI[of "\<lambda>j. j \<in> fibre a i \<and> cinner (Y j) (Y l) \<noteq> 0" j]) (use j ov in blast)
    thus "\<omega> j = h l" unfolding h_def by (intro same[OF j _ l ov]) blast+
  qed
  have "mover (fibre a i) Y (e i) (e p) = mscale 1 (mover (fibre a p) Y (e i) (e p))"
  proof (rule mover_unique[OF B(1) B(2)])
    show "diagonal_on (fibre a p) Y (mover (fibre a i) Y (e i) (e p))" unfolding W by (rule spectral_diagonal[OF B(1)])
    show "mover (fibre a i) Y (e i) (e p) *v e i = 1 *s e p" using mover_moves[OF B(1) B(2)] by simp
  qed
  moreover have "mscale 1 M = M" for M :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff)
  ultimately show ?thesis using ip link by metis
qed

text \<open>Part (a): the $x_k$ belong to one orthonormal basis, up to phases, and the graph of linked indices is not connected.\<close>

lemma remove_phases:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = c k *s e (a k)"
  shows "\<exists>x' y' Y'. zero_limit t x' y' (\<lambda>k. e (a k)) Y' \<and> (\<forall>k. \<exists>b. b \<noteq> 0 \<and> Y' k = b *s Y k)"
proof -
  have c: "cmod (c k) = 1" for k
  proof -
    have "cnj (c k) * c k = 1" using zero_limit_relations(1)[OF Z d, of k] unfolding X by (simp add: cinner_scale_left cinner_scale_right e mult.commute)
    hence "complex_of_real ((cmod (c k))\<^sup>2) = 1" using complex_norm_square[of "c k"] by (simp add: mult.commute)
    hence "(cmod (c k))\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
    thus ?thesis using norm_ge_zero[of "c k"] by (auto simp: power2_eq_1_iff)
  qed
  have "zero_limit t (\<lambda>n k. cnj (c k) *s x n k) (\<lambda>n k. cnj (c k) *s y n k) (\<lambda>k. cnj (c k) *s X k) (\<lambda>k. cnj (c k) *s Y k)"
    by (rule zero_limit_phases[OF Z]) (simp add: c)
  moreover have "cnj (c k) *s X k = e (a k)" for k unfolding X vec.scale_scale unit_phase(1)[OF c] by simp
  moreover have "cnj (c k) \<noteq> 0" for k using c[of k] by auto
  ultimately have "zero_limit t (\<lambda>n k. cnj (c k) *s x n k) (\<lambda>n k. cnj (c k) *s y n k) (\<lambda>k. e (a k)) (\<lambda>k. cnj (c k) *s Y k)"
    and "\<forall>k. \<exists>b. b \<noteq> 0 \<and> cnj (c k) *s Y k = b *s Y k" by (simp, blast)
  thus ?thesis by blast
qed

lemma linked_phases:
  assumes "\<And>k. \<exists>b. b \<noteq> 0 \<and> y' k = b *s y k"
  shows "linked K y' i p \<longleftrightarrow> linked K y i p"
proof -
  have "diagonal_on L y' B \<longleftrightarrow> diagonal_on L y B" for L B
  proof -
    have "(\<exists>\<beta>. B *v y' k = \<beta> *s y' k) \<longleftrightarrow> (\<exists>\<beta>. B *v y k = \<beta> *s y k)" for k
    proof -
      obtain b where b: "b \<noteq> 0" "y' k = b *s y k" using assms by blast
      have "B *v y' k = \<beta> *s y' k \<longleftrightarrow> B *v y k = \<beta> *s y k" for \<beta>
      proof -
        have "B *v y' k = \<beta> *s y' k \<longleftrightarrow> b *s (B *v y k) = b *s (\<beta> *s y k)" unfolding b(2) matrix_vector_scale by (simp add: vec.scale_scale mult.commute)
        thus ?thesis using b(1) by (simp only: vector_mul_lcancel) simp
      qed
      thus ?thesis by simp
    qed
    thus ?thesis unfolding diagonal_on_def by simp
  qed
  thus ?thesis unfolding linked_def by simp
qed

theorem limit_not_disconnected:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "4 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = c k *s e (a k)" and \<Gamma>: "(i0, p0) \<notin> {(i, p). i \<noteq> p \<and> linked (fibre a) Y i p}\<^sup>*"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  obtain x' y' Y' where Z': "zero_limit t x' y' (\<lambda>k. e (a k)) Y'" and Y': "\<And>k. \<exists>b. b \<noteq> 0 \<and> Y' k = b *s Y k"
    using remove_phases[OF Z d2 e X] by blast
  note L = linked_phases[of Y' Y, OF Y']
  define C where "C = {i. (i0, i) \<in> {(i, p). i \<noteq> p \<and> linked (fibre a) Y i p}\<^sup>*}"
  have cut: "\<not> linked (fibre a) Y' i p" if "i \<in> C" "p \<notin> C" for i p
  proof
    assume "linked (fibre a) Y' i p"
    hence "(i, p) \<in> {(i, p). i \<noteq> p \<and> linked (fibre a) Y i p}" using that L by auto
    hence "p \<in> C" using that(1) unfolding C_def by (auto intro: rtrancl_into_rtrancl)
    thus False using that(2) by blast
  qed
  have i0: "i0 \<in> C" "p0 \<notin> C" using \<Gamma> unfolding C_def by auto
  note B = limit_basis_facts[OF Z' d2 e refl]
  show False
  proof (cases "\<exists>j l. a j \<noteq> a l \<and> cinner (Y' j) (Y' l) = 0")
    case False
    thus ?thesis using overlaps_nonzero_impossible[OF Z' d e refl] by blast
  next
    case True
    then obtain j l where jl: "a j \<noteq> a l" "cinner (Y' j) (Y' l) = 0" by blast
    obtain i p where ip: "i \<noteq> p" "linked (fibre a) Y' i p" and same: "mover (fibre a i) Y' (e i) (e p) = mover (fibre a p) Y' (e i) (e p)"
      using largest_overlap[OF Z' d2 e refl jl] by blast
    have "linked (fibre a) Y' p i" using ip(2) unfolding linked_def by blast
    hence side: "(i \<in> C) = (p \<in> C)" using cut ip(2) by blast
    obtain q where q: "(q \<in> C) \<noteq> (i \<in> C)" using i0 by blast
    have qip: "q \<noteq> i" "q \<noteq> p" using q side by auto
    obtain c1 where c1: "tied (fibre a i) (fibre a q) Y' (e i) (e q) c1" using cut_relation(2)[OF Z' d2 e refl cut q] by blast
    obtain c2 where c2: "tied (fibre a p) (fibre a q) Y' (e p) (e q) c2" using cut_relation(2)[OF Z' d2 e refl cut, where i = q and p = p] q side by blast
    show False by (rule no_common_mover[OF B(1) B(1) B(1) _ _ _ _ _ _ _ c1 c2 same]) (use B(2) e ip(1) qip in auto)
  qed
qed

text \<open>Part (d): there are two orthonormal vectors $e_1,e_2$ such that every $x_k$ is a multiple of one of them or orthogonal
to both, and no pair satisfies both $x_j\perp x_k$ and $y_j\perp y_k$.\<close>

lemma two_isolated_tied:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "cinner e e = 1" "cinner e' e' = 1" "cinner e e' = 0"
    and K: "\<And>k. k \<in> K \<Longrightarrow> X k = e" "\<And>k. k \<notin> K \<Longrightarrow> cinner e (X k) = 0" and K': "\<And>k. k \<in> K' \<Longrightarrow> X k = e'" "\<And>k. k \<notin> K' \<Longrightarrow> cinner e' (X k) = 0"
    and nz: "\<And>j k. cinner (X j) (X k) = 0 \<Longrightarrow> cinner (Y j) (Y k) \<noteq> 0"
  shows "\<exists>c. tied K K' Y e' e c"
proof -
  note D = zero_limitD[OF Z] and R = zero_limit_relations[OF Z d]
  have B: "basis_on K Y" "basis_on K' Y" by (rule isolated_basis[OF Z d e(1) K], assumption+, rule isolated_basis[OF Z d e(2) K'])
  have ub: "unbiased_to L Y (X k)" for L k unfolding unbiased_to_def using R(5)[of k] by (simp add: cmod_cinner_commute[of "Y _"])
  obtain k1 k2 where k12: "k1 \<in> K" "k2 \<in> K'" using nonempty_basis[OF B(1)] nonempty_basis[OF B(2)] by blast
  have ue: "unbiased_to L Y e" "unbiased_to L Y e'" for L using ub[of L k1] ub[of L k2] K(1)[OF k12(1)] K'(1)[OF k12(2)] by simp_all
  have KK: "K \<inter> K' = {}"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain k where "X k = e" "X k = e'" using K(1) K'(1) by blast
    thus False using e by simp
  qed
  have th: "(\<lambda>n. complex_of_real (t n / t n)) \<longlonglongrightarrow> 1" using D(2) by simp
  have lim: "(\<lambda>n. cinner (x n j) (x n l) / of_real (t n)) \<longlonglongrightarrow> 1 / of_nat CARD('d) / cinner (Y l) (Y j)" if o: "cinner (X j) (X l) = 0" for j l
  proof -
    have jl: "l \<noteq> j" using o R(1)[of l] by auto
    have nYl: "cinner (Y l) (Y j) \<noteq> 0" using nz[OF o] cinner_zero_flip by blast
    have n0: "cinner (x n j) (x n l) * cinner (y n l) (y n j) = of_real (tau CARD('d) (t n))" for n by (rule normal_decompositionD(4)[OF D(1)]) (use jl in simp)
    have \<tau>0: "tau CARD('d) (t n) \<noteq> 0" for n
    proof -
      have "0 < real CARD('d) + t n" by (rule parameter_bounds(1)[OF D(3,4)]) (use d in simp)
      thus ?thesis unfolding tau_def using D(2)[of n] by simp
    qed
    have "cinner (x n j) (x n l) / of_real (t n) = complex_of_real (tau CARD('d) (t n)) / of_real (t n) / cinner (y n l) (y n j)" for n
    proof -
      have "cinner (y n l) (y n j) \<noteq> 0" using n0[of n] \<tau>0[of n] by auto
      thus ?thesis unfolding n0[symmetric] by simp
    qed
    moreover have "(\<lambda>n. complex_of_real (tau CARD('d) (t n)) / of_real (t n) / cinner (y n l) (y n j)) \<longlonglongrightarrow> 1 / of_real (real CARD('d)) / cinner (Y l) (Y j)"
      by (intro tendsto_divide[OF tau_ratio[OF D(5) _ th]] tendsto_cinner D nYl) simp
    ultimately show ?thesis by simp
  qed
  have "\<exists>G R. (\<forall>j\<in>K. \<forall>l\<in>K'. 1 / of_nat CARD('d) / cinner (Y l) (Y j) = G j + R l) \<and>
      (\<forall>w. spectral K Y (\<lambda>k. cnj (G k)) *v w + spectral K' Y (\<lambda>k. cnj (R k)) *v w = (1 * cinner e' w) *s e)"
  proof (rule two_clusters[OF Z d B(1) K(1) B(2) K'(1) KK e(1,2) th])
    show "(\<lambda>n. cinner (x n j) (x n l) / of_real (t n)) \<longlonglongrightarrow> 1 / of_nat CARD('d) / cinner (Y l) (Y j)" if "j \<in> K" "l \<in> K'" for j l
      by (rule lim) (simp add: K(1)[OF that(1)] K'(1)[OF that(2)] e)
    show "(\<lambda>n. cinner (x n j) (x n k) * cinner (x n k) (x n l) / of_real (t n)) \<longlonglongrightarrow> 0" if "j \<in> K" "l \<in> K'" "k \<notin> K" "k \<notin> K'" for j l k
    proof -
      have o: "cinner (X j) (X k) = 0" "cinner (X k) (X l) = 0"
        using K(2)[OF that(3)] cinner_zero_flip[OF K'(2)[OF that(4)]] K(1)[OF that(1)] K'(1)[OF that(2)] by simp_all
      have "(\<lambda>n. cinner (x n j) (x n k) / of_real (t n) * cinner (x n k) (x n l)) \<longlonglongrightarrow> 1 / of_nat CARD('d) / cinner (Y k) (Y j) * cinner (X k) (X l)"
        by (intro tendsto_mult lim o tendsto_cinner D)
      thus ?thesis unfolding o by simp
    qed
  qed
  then obtain G R where GR: "\<And>w. spectral K Y (\<lambda>k. cnj (G k)) *v w + spectral K' Y (\<lambda>k. cnj (R k)) *v w = cinner e' w *s e" by auto
  show ?thesis by (rule tied_if_sum[OF B(1) ue(2) B(2) ue(2) e(2,1) cinner_zero_flip[OF e(3)] spectral_diagonal[OF B(1)] spectral_diagonal[OF B(2)] GR])
qed

theorem limit_without_isolated_pair:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes Z: "zero_limit t x y X Y" and d: "4 \<le> CARD('d)" and e: "cinner e e = 1" "cinner e' e' = 1" "cinner e e' = 0"
    and X: "\<And>k. (\<exists>c. X k = c *s e) \<or> (\<exists>c. X k = c *s e') \<or> cinner e (X k) = 0 \<and> cinner e' (X k) = 0"
    and nz: "\<And>j k. cinner (X j) (X k) = 0 \<Longrightarrow> cinner (Y j) (Y k) \<noteq> 0"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  have ne: "cinner e' e = 0" by (rule cinner_zero_flip[OF e(3)])
  define K K' where "K = {k. \<exists>c. X k = c *s e}" and "K' = {k. \<exists>c. X k = c *s e'}"
  note R = zero_limit_relations[OF Z d2]
  define s where "s k = (if k \<in> K then cinner (X k) e else if k \<in> K' then cinner (X k) e' else 1)" for k
  have cs: "cmod (cinner (X k) v) = 1 \<and> cinner (X k) v *s X k = v" if "X k = c *s v" "cinner v v = 1" for k c v
  proof -
    have "cnj c * c = 1" using R(1)[of k] that by (simp add: cinner_scale_left cinner_scale_right mult.commute)
    moreover have "cmod c = 1"
    proof -
      have "complex_of_real ((cmod c)\<^sup>2) = 1" using calculation complex_norm_square[of c] by (simp add: mult.commute)
      hence "(cmod c)\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
      thus ?thesis using norm_ge_zero[of c] by (auto simp: power2_eq_1_iff)
    qed
    ultimately show ?thesis using that by (simp add: cinner_scale_left vec.scale_scale)
  qed
  have s1: "cmod (s k) = 1" for k
  proof -
    have "cmod (cinner (X k) e) = 1" if k: "k \<in> K"
    proof -
      obtain c where "X k = c *s e" using k unfolding K_def by blast
      from cs[OF this e(1)] show ?thesis by blast
    qed
    moreover have "cmod (cinner (X k) e') = 1" if k: "k \<in> K'"
    proof -
      obtain c where "X k = c *s e'" using k unfolding K'_def by blast
      from cs[OF this e(2)] show ?thesis by blast
    qed
    ultimately show ?thesis unfolding s_def by simp
  qed
  have KK: "k \<notin> K'" if "k \<in> K" for k
  proof
    assume "k \<in> K'"
    then obtain a b where ab: "X k = a *s e" "X k = b *s e'" using \<open>k \<in> K\<close> unfolding K_def K'_def by blast
    have "cinner (X k) (X k) = 0" by (subst (1) ab(1), subst ab(2)) (simp add: cinner_scale_left cinner_scale_right e)
    thus False using R(1)[of k] by simp
  qed
  have sK: "s k *s X k = e" if k: "k \<in> K" for k
  proof -
    obtain c where "X k = c *s e" using k unfolding K_def by blast
    from cs[OF this e(1)] show ?thesis using k unfolding s_def by simp
  qed
  have sK': "s k *s X k = e'" if k: "k \<in> K'" for k
  proof -
    obtain c where "X k = c *s e'" using k unfolding K'_def by blast
    from cs[OF this e(2)] show ?thesis using k KK[of k] unfolding s_def by auto
  qed
  have oK: "cinner e (s k *s X k) = 0" if "k \<notin> K" for k
    using that X[of k] unfolding K_def by (auto simp: cinner_scale_right e)
  have oK': "cinner e' (s k *s X k) = 0" if "k \<notin> K'" for k
    using that X[of k] unfolding K'_def by (auto simp: cinner_scale_right ne)
  note Z' = zero_limit_phases[OF Z, of s, OF s1]
  note R' = zero_limit_relations[OF Z' d2]
  have s0: "s k \<noteq> 0" for k using s1[of k] by auto
  have nz': "cinner (s j *s Y j) (s k *s Y k) \<noteq> 0" if "cinner (s j *s X j) (s k *s X k) = 0" for j k
    using that nz[of j k] s0 by (simp add: cinner_scale_left cinner_scale_right)
  obtain c where c: "tied K K' (\<lambda>k. s k *s Y k) e' e c"
    using two_isolated_tied[OF Z' d2 e, of K K', OF sK oK sK' oK' nz'] by blast
  have B: "basis_on K (\<lambda>k. s k *s Y k)" "basis_on K' (\<lambda>k. s k *s Y k)"
    by (rule isolated_basis[OF Z' d2 e(1) sK oK], assumption+, rule isolated_basis[OF Z' d2 e(2) sK' oK'])
  have ub: "unbiased_to L (\<lambda>k. s k *s Y k) v" if "v \<in> range (\<lambda>k. s k *s X k)" for L v
    using that R'(5) unfolding unbiased_to_def by (auto simp: cmod_cinner_commute[of "s _ *s Y _"])
  have eV: "e \<in> range (\<lambda>k. s k *s X k)" "e' \<in> range (\<lambda>k. s k *s X k)"
  proof -
    obtain k1 k2 where k: "k1 \<in> K" "k2 \<in> K'" using nonempty_basis[OF B(1)] nonempty_basis[OF B(2)] by blast
    show "e \<in> range (\<lambda>k. s k *s X k)" by (rule image_eqI[of _ _ k1]) (simp_all add: sK[OF k(1)])
    show "e' \<in> range (\<lambda>k. s k *s X k)" by (rule image_eqI[of _ _ k2]) (simp_all add: sK'[OF k(2)])
  qed
  define b where "b m = matrix_power (mover K' (\<lambda>k. s k *s Y k) e' e) m *v e'" for m
  note M = mover_cycle[where V = "range (\<lambda>k. s k *s X k)", OF B ub ub e(2) eV(2,1) c, folded b_def]
  obtain h :: "'d \<Rightarrow> nat" where h: "bij_betw h UNIV {0..<CARD('d)}" using ex_bij_betw_finite_nat[of "UNIV :: 'd set"] by auto
  have hl: "h i < CARD('d)" for i using bij_betwE[OF h] by auto
  have hi: "h i = h j \<longleftrightarrow> i = j" for i j using bij_betw_imp_inj_on[OF h] by (auto simp: inj_eq)
  have ho: "\<exists>i. h i = l" if "l < CARD('d)" for l using bij_betw_imp_surj_on[OF h] that by (metis atLeastLessThan_iff image_iff zero_le)
  have on: "cinner (b (h i)) (b (h p)) = (if i = p then 1 else 0)" for i p using M(1)[OF _ _ hl hl] by (simp add: hi)
  have "\<exists>i \<beta>. s k *s X k = \<beta> *s b (h i)" for k
  proof -
    obtain l \<beta> where l: "l < CARD('d)" "s k *s X k = \<beta> *s b l" using M(3)[of "s k *s X k"] by blast
    obtain i where "h i = l" using ho[OF l(1)] by blast
    thus ?thesis using l(2) by blast
  qed
  hence "\<forall>k. \<exists>i\<beta>. s k *s X k = snd i\<beta> *s b (h (fst i\<beta>))" by simp
  from choice[OF this] obtain F where F: "\<And>k. s k *s X k = snd (F k) *s b (h (fst (F k)))" by blast
  define a where "a k = fst (F k)" for k
  define \<beta> where "\<beta> k = snd (F k)" for k
  have ab: "s k *s X k = \<beta> k *s b (h (a k))" for k unfolding a_def \<beta>_def by (rule F)
  have "\<exists>x' y' Y'. zero_limit t x' y' (\<lambda>k. b (h (a k))) Y' \<and> (\<forall>k. \<exists>b. b \<noteq> 0 \<and> Y' k = b *s (s k *s Y k))"
    by (rule remove_phases[OF Z' d2, where e = "\<lambda>i. b (h i)" and c = \<beta> and a = a, OF on ab])
  then obtain x' y' Y' where Z2: "zero_limit t x' y' (\<lambda>k. b (h (a k))) Y'" and Y': "\<forall>k. \<exists>b. b \<noteq> 0 \<and> Y' k = b *s (s k *s Y k)"
    by (elim exE conjE) (rule that; assumption)
  show False
  proof (rule overlaps_nonzero_impossible[OF Z2 d, of "\<lambda>i. b (h i)" a])
    show "cinner (b (h i)) (b (h p)) = (if i = p then 1 else 0)" for i p by (rule on)
    show "cinner (Y' j) (Y' l) \<noteq> 0" if "a j \<noteq> a l" for j l
    proof -
      have "cinner (s j *s X j) (s l *s X l) = 0" unfolding ab cinner_scale_left cinner_scale_right on using that by simp
      hence "cinner (s j *s Y j) (s l *s Y l) \<noteq> 0" by (rule nz')
      moreover obtain p q where "p \<noteq> 0" "Y' j = p *s (s j *s Y j)" "q \<noteq> 0" "Y' l = q *s (s l *s Y l)" using Y'[rule_format, of j] Y'[rule_format, of l] by (elim exE conjE) (rule that; assumption)
      ultimately show ?thesis by (simp only: cinner_scale_left cinner_scale_right) simp
    qed
  qed simp
qed

end

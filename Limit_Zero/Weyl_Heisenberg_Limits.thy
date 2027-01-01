theory Weyl_Heisenberg_Limits
  imports Excluded_Limits
begin

section \<open>Weyl--Heisenberg orbits in prime dimension\<close>

text \<open>Indices are residues modulo $d$. The clock matrix has the entries $\omega(j)=e^{2\pi ij/d}$.\<close>

definition clock :: "('d::{finite, comm_ring_1} \<Rightarrow> complex) \<Rightarrow> bool" where
  "clock \<omega> \<longleftrightarrow> (\<forall>n. \<omega> (of_nat n) = cis (2 * pi * real n / real CARD('d)))"

lemma of_nat_card_zero: "of_nat CARD('d) = (0 :: 'd::{finite, comm_ring_1})"
proof -
  have "bij (\<lambda>x :: 'd. x + 1)" by (rule bij_betw_byWitness[where f' = "\<lambda>x. x - 1"]) auto
  hence "(\<Sum>x\<in>UNIV. x + 1) = (\<Sum>x\<in>(UNIV :: 'd set). x)" by (rule sum.reindex_bij_betw)
  thus ?thesis by (simp add: sum.distrib)
qed

lemma of_nat_zero_iff:
  assumes p: "prime CARD('d::{finite, comm_ring_1})"
  shows "(of_nat n :: 'd) = 0 \<longleftrightarrow> CARD('d) dvd n"
proof
  assume n: "(of_nat n :: 'd) = 0"
  show "CARD('d) dvd n"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "coprime CARD('d) n" using p by (simp add: prime_imp_coprime)
    hence "gcd (int n) (int CARD('d)) = 1" by (simp add: coprime_iff_gcd_eq_1 gcd.commute)
    then obtain u v where "u * int n + v * int CARD('d) = 1" using bezout_int[of "int n" "int CARD('d)"] by auto
    from arg_cong[OF this, of "of_int :: int \<Rightarrow> 'd"] have "of_int u * of_nat n + of_int v * of_nat CARD('d) = (1 :: 'd)" by simp
    thus False unfolding n of_nat_card_zero by simp
  qed
next
  assume "CARD('d) dvd n"
  then obtain k where "n = CARD('d) * k" by blast
  thus "(of_nat n :: 'd) = 0" using of_nat_card_zero[where 'd = 'd] by simp
qed

lemma residue_of_nat:
  assumes p: "prime CARD('d::{finite, comm_ring_1})"
  shows "\<exists>n. (a :: 'd) = of_nat n"
proof -
  have le: "m = n" if "m \<le> n" "n < CARD('d)" "(of_nat m :: 'd) = of_nat n" for m n
  proof -
    have "(of_nat (n - m) :: 'd) = 0" using that by (simp add: of_nat_diff)
    hence "CARD('d) dvd n - m" using of_nat_zero_iff[OF p] by blast
    moreover have "n - m < CARD('d)" using that(2) by linarith
    ultimately show ?thesis using that(1) by (auto dest: dvd_imp_le)
  qed
  have "inj_on (of_nat :: nat \<Rightarrow> 'd) {0..<CARD('d)}"
  proof (rule inj_onI)
    fix m n assume "m \<in> {0..<CARD('d)}" "n \<in> {0..<CARD('d)}" "(of_nat m :: 'd) = of_nat n"
    thus "m = n" using le[of m n] le[of n m] by (cases "m \<le> n") auto
  qed
  hence "card ((of_nat :: nat \<Rightarrow> 'd) ` {0..<CARD('d)}) = CARD('d)" by (simp add: card_image)
  hence "(of_nat :: nat \<Rightarrow> 'd) ` {0..<CARD('d)} = UNIV" by (intro card_subset_eq) auto
  thus ?thesis by blast
qed

lemma residue_inverse:
  assumes p: "prime CARD('d::{finite, comm_ring_1})" and a: "(a :: 'd) \<noteq> 0"
  shows "\<exists>b. a * b = 1"
proof -
  obtain n where n: "a = of_nat n" using residue_of_nat[OF p] by blast
  hence "\<not> CARD('d) dvd n" using a of_nat_zero_iff[OF p] by blast
  hence "coprime CARD('d) n" using p by (simp add: prime_imp_coprime)
  hence "gcd (int n) (int CARD('d)) = 1" by (simp add: coprime_iff_gcd_eq_1 gcd.commute)
  then obtain u v where "u * int n + v * int CARD('d) = 1" using bezout_int[of "int n" "int CARD('d)"] by auto
  from arg_cong[OF this, of "of_int :: int \<Rightarrow> 'd"] have "of_int u * of_nat n + of_int v * of_nat CARD('d) = (1 :: 'd)" by simp
  hence "a * of_int u = 1" unfolding n of_nat_card_zero by (simp add: mult.commute)
  thus ?thesis ..
qed

lemma clock_facts:
  fixes \<omega> :: "'d::{finite, comm_ring_1} \<Rightarrow> complex"
  assumes p: "prime CARD('d)" and \<omega>: "clock \<omega>"
  shows "\<omega> (a + b) = \<omega> a * \<omega> b" "cmod (\<omega> a) = 1" "\<omega> 0 = 1" "\<omega> a = 1 \<longleftrightarrow> a = 0"
proof -
  have c: "\<omega> (of_nat n) = cis (2 * pi * real n / real CARD('d))" for n using \<omega> unfolding clock_def by blast
  obtain m n where mn: "a = of_nat m" "b = of_nat n" using residue_of_nat[OF p] by metis
  show "\<omega> (a + b) = \<omega> a * \<omega> b" unfolding mn of_nat_add[symmetric] c cis_mult by (simp add: add_divide_distrib distrib_left)
  show "cmod (\<omega> a) = 1" unfolding mn c by simp
  show "\<omega> 0 = 1" using c[of 0] by simp
  have "cis (2 * pi * real m / real CARD('d)) = exp (2 * of_real pi * \<i> * of_nat m / of_nat CARD('d))" by (simp add: cis_conv_exp mult_ac)
  hence "\<omega> a = 1 \<longleftrightarrow> CARD('d) dvd m" unfolding mn c using complex_root_unity_eq_1[of "CARD('d)" m] by (simp add: Suc_le_eq)
  thus "\<omega> a = 1 \<longleftrightarrow> a = 0" unfolding mn of_nat_zero_iff[OF p] .
qed

text \<open>The operator \<open>weyl \<omega> (a, b)\<close> is $X^aZ^b$.\<close>

definition weyl :: "('d \<Rightarrow> complex) \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> complex ^ ('d::{finite, comm_ring_1})" where
  "weyl \<omega> g v = (\<chi> i. \<omega> (snd g * (i - fst g)) * v $ (i - fst g))"

definition stabilizer_state :: "('d \<Rightarrow> complex) \<Rightarrow> complex ^ ('d::{finite, comm_ring_1}) \<Rightarrow> bool" where
  "stabilizer_state \<omega> v \<longleftrightarrow> (\<exists>h c. h \<noteq> 0 \<and> weyl \<omega> h v = c *s v)"

definition symplectic :: "'d::{finite, comm_ring_1} \<times> 'd \<Rightarrow> 'd \<times> 'd \<Rightarrow> 'd" where
  "symplectic g h = snd g * fst h - snd h * fst g"

context
  fixes \<omega> :: "'d::{finite, comm_ring_1} \<Rightarrow> complex"
  assumes p: "prime CARD('d)" and \<omega>: "clock \<omega>"
begin

lemma cancel_right: "b * c = 1 \<Longrightarrow> a * c * b = a" "b * c = 1 \<Longrightarrow> a * b * c = a" "b * c = 1 \<Longrightarrow> b * a * c = a" for a b c :: 'd
proof -
  assume bc: "b * c = 1"
  have "a * c * b = a * (b * c)" "a * b * c = a * (b * c)" "b * a * c = a * (b * c)" by (simp_all only: mult_ac)
  thus "a * c * b = a" "a * b * c = a" "b * a * c = a" unfolding bc by simp_all
qed

lemma weyl_scale: "weyl \<omega> g (c *s v) = c *s weyl \<omega> g v"
  by (simp add: weyl_def vec_eq_iff mult_ac)

lemma weyl_mult: "weyl \<omega> g (weyl \<omega> h v) = \<omega> (snd g * fst h) *s weyl \<omega> (g + h) v"
proof -
  have "\<omega> (snd g * (i - fst g)) * \<omega> (snd h * (i - fst g - fst h)) = \<omega> (snd g * fst h) * \<omega> ((snd g + snd h) * (i - (fst g + fst h)))" for i
    unfolding clock_facts(1)[OF p \<omega>, symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
  thus ?thesis by (simp add: weyl_def vec_eq_iff mult.assoc[symmetric] diff_diff_eq)
qed

lemma weyl_zero: "weyl \<omega> 0 v = v"
  by (simp add: weyl_def vec_eq_iff clock_facts(3)[OF p \<omega>])

lemma weyl_isometry: "cinner (weyl \<omega> g u) (weyl \<omega> g v) = cinner u v"
proof -
  have q: "cnj (\<omega> a * s) * (\<omega> a * t) = cnj s * t" for a s t
  proof -
    have "cnj (\<omega> a * s) * (\<omega> a * t) = (cnj (\<omega> a) * \<omega> a) * (cnj s * t)" by (simp only: complex_cnj_mult mult_ac)
    thus ?thesis unfolding unit_phase(1)[OF clock_facts(2)[OF p \<omega>]] by simp
  qed
  have "cinner (weyl \<omega> g u) (weyl \<omega> g v) = (\<Sum>i\<in>UNIV. cnj (u $ (i - fst g)) * v $ (i - fst g))"
    unfolding cinner_def weyl_def by (intro sum.cong refl) (simp add: q del: complex_cnj_mult)
  also have "\<dots> = (\<Sum>i\<in>UNIV. cnj (u $ i) * v $ i)"
    by (rule sum.reindex_bij_betw[of "\<lambda>i. i - fst g"]) (rule bij_betw_byWitness[where f' = "\<lambda>x. x + fst g"], auto)
  finally show ?thesis by (simp add: cinner_def)
qed

lemma chi_nonzero: "\<omega> a \<noteq> 0"
  using clock_facts(2)[OF p \<omega>, of a] by auto

lemma weyl_commute: "weyl \<omega> h (weyl \<omega> g v) = \<omega> (symplectic h g) *s weyl \<omega> g (weyl \<omega> h v)"
proof -
  have "\<omega> (snd h * fst g) = \<omega> (symplectic h g) * \<omega> (snd g * fst h)"
    unfolding clock_facts(1)[OF p \<omega>, symmetric] symplectic_def by simp
  thus ?thesis unfolding weyl_mult by (simp add: add.commute vec.scale_scale)
qed

text \<open>Inner products in an orbit depend only on the difference of the operators, up to phases.\<close>

lemma weyl_overlap: "\<exists>c. c \<noteq> 0 \<and> cinner (weyl \<omega> g u) (weyl \<omega> k v) = c * cinner u (weyl \<omega> (k - g) v)"
proof -
  have "weyl \<omega> g (weyl \<omega> (k - g) v) = \<omega> (snd g * fst (k - g)) *s weyl \<omega> k v" unfolding weyl_mult by simp
  hence "cinner u (weyl \<omega> (k - g) v) = \<omega> (snd g * fst (k - g)) * cinner (weyl \<omega> g u) (weyl \<omega> k v)"
    using weyl_isometry[of g u "weyl \<omega> (k - g) v"] by (simp add: cinner_scale_right)
  hence "cinner (weyl \<omega> g u) (weyl \<omega> k v) = (1 / \<omega> (snd g * fst (k - g))) * cinner u (weyl \<omega> (k - g) v)" using chi_nonzero by simp
  moreover have "1 / \<omega> (snd g * fst (k - g)) \<noteq> 0" using chi_nonzero by simp
  ultimately show ?thesis by blast
qed

lemma multiples_of: "symplectic h g = 0 \<Longrightarrow> h \<noteq> 0 \<Longrightarrow> \<exists>m. g = (m * fst h, m * snd h)" for h g :: "'d \<times> 'd"
proof -
  assume s: "symplectic h g = 0" and h: "h \<noteq> 0"
  have eq: "snd h * fst g = snd g * fst h" using s by (simp add: symplectic_def)
  show ?thesis
  proof (cases "fst h = 0")
    case False
    from residue_inverse[OF p this] obtain b where b: "fst h * b = 1" ..
    have "fst g * b * fst h = fst g" by (rule cancel_right(1)[OF b])
    moreover have "fst g * b * snd h = snd g"
    proof -
      have "fst g * b * snd h = (snd h * fst g) * b" by (simp only: mult_ac)
      also have "\<dots> = snd g * (fst h * b)" unfolding eq by (simp only: mult_ac)
      finally show ?thesis unfolding b by simp
    qed
    ultimately show ?thesis by (intro exI[of _ "fst g * b"] prod_eqI) (simp_all only: fst_conv snd_conv)
  next
    case True
    hence "snd h \<noteq> 0" using h by (simp add: prod_eq_iff)
    from residue_inverse[OF p this] obtain b where b: "snd h * b = 1" ..
    have "snd g * b * snd h = snd g" by (rule cancel_right(1)[OF b])
    moreover have "fst g = 0"
    proof -
      have "fst g = (snd h * fst g) * b" by (rule cancel_right(3)[OF b, symmetric])
      thus ?thesis unfolding eq True by simp
    qed
    ultimately show ?thesis using True by (intro exI[of _ "snd g * b"] prod_eqI) (simp_all only: fst_conv snd_conv mult_zero_right)
  qed
qed

lemma eigen_multiples:
  assumes v: "weyl \<omega> h v = c *s v"
  shows "\<exists>s. weyl \<omega> (m * fst h, m * snd h) v = s *s v"
proof -
  have "\<exists>s. weyl \<omega> (of_nat n * fst h, of_nat n * snd h) v = s *s v" for n
  proof (induction n)
    case 0 show ?case using weyl_zero[of v] by (intro exI[of _ 1]) (simp add: zero_prod_def)
  next
    case (Suc n)
    let ?g = "(of_nat n * fst h, of_nat n * snd h)"
    obtain s where s: "weyl \<omega> ?g v = s *s v" using Suc by blast
    have "\<omega> (snd h * fst ?g) *s weyl \<omega> (h + ?g) v = (s * c) *s v" unfolding weyl_mult[symmetric] s weyl_scale v by (simp add: vec.scale_scale)
    hence "(1 / \<omega> (snd h * fst ?g)) *s (\<omega> (snd h * fst ?g) *s weyl \<omega> (h + ?g) v) = (1 / \<omega> (snd h * fst ?g)) *s ((s * c) *s v)" by simp
    hence "weyl \<omega> (h + ?g) v = (1 / \<omega> (snd h * fst ?g) * (s * c)) *s v" using chi_nonzero by (simp add: vec.scale_scale)
    moreover have "h + ?g = (of_nat (Suc n) * fst h, of_nat (Suc n) * snd h)" by (simp add: prod_eq_iff algebra_simps)
    ultimately show ?case by metis
  qed
  moreover obtain n where "m = of_nat n" using residue_of_nat[OF p] by blast
  ultimately show ?thesis by blast
qed

text \<open>The orbit of a stabilizer state is an orthonormal basis, up to phases.\<close>

lemma stabilizer_orbit:
  assumes v: "weyl \<omega> h v = c *s v" and h: "h \<noteq> 0" and u: "cinner v v = 1"
  shows "\<exists>e s. (\<forall>i p. cinner (e i) (e p) = (if i = p then 1 else 0)) \<and> (\<forall>g. weyl \<omega> g v = s g *s e (symplectic h g))"
proof -
  have add: "symplectic h (k - g) = symplectic h k - symplectic h g" for k g by (simp add: symplectic_def algebra_simps)
  have cc: "cnj c * c = 1" using weyl_isometry[of h v v] unfolding v by (simp add: cinner_scale_left cinner_scale_right u mult.commute)
  have orth: "cinner v (weyl \<omega> g v) = 0" if "symplectic h g \<noteq> 0" for g
  proof -
    have "cinner v (weyl \<omega> g v) = cinner (weyl \<omega> h v) (weyl \<omega> h (weyl \<omega> g v))" unfolding weyl_isometry ..
    also have "\<dots> = \<omega> (symplectic h g) * (cnj c * c) * cinner v (weyl \<omega> g v)"
      unfolding weyl_commute[of h g] v weyl_scale cinner_scale_left cinner_scale_right by (simp add: mult_ac)
    finally have "(1 - \<omega> (symplectic h g)) * cinner v (weyl \<omega> g v) = 0" unfolding cc by (simp add: algebra_simps)
    thus ?thesis using that clock_facts(4)[OF p \<omega>, of "symplectic h g"] by simp
  qed
  have par: "\<exists>s. weyl \<omega> g v = s *s v" if "symplectic h g = 0" for g
    using multiples_of[OF that h] eigen_multiples[OF v] by metis
  have "\<exists>g. symplectic h g = i" for i
  proof (cases "fst h = 0")
    case False
    from residue_inverse[OF p this] obtain b where b: "fst h * b = 1" ..
    have "symplectic h (0, - (i * b)) = i" using cancel_right(1)[OF b, of i] by (simp add: symplectic_def)
    thus ?thesis ..
  next
    case True
    hence "snd h \<noteq> 0" using h by (simp add: prod_eq_iff)
    from residue_inverse[OF p this] obtain b where b: "snd h * b = 1" ..
    have "symplectic h (b * i, 0) = i" using b by (simp add: symplectic_def mult.assoc[symmetric])
    thus ?thesis ..
  qed
  hence "\<forall>i. \<exists>g. symplectic h g = i" by blast
  from choice[OF this] obtain r where r: "\<And>i. symplectic h (r i) = i" by blast
  define e where "e i = weyl \<omega> (r i) v" for i
  have on: "cinner (e i) (e q) = (if i = q then 1 else 0)" for i q
  proof (cases "i = q")
    case False
    obtain s where s: "cinner (e i) (e q) = s * cinner v (weyl \<omega> (r q - r i) v)" unfolding e_def using weyl_overlap by blast
    have "symplectic h (r q - r i) \<noteq> 0" using False unfolding add r by auto
    thus ?thesis using s orth False by simp
  qed (simp add: e_def weyl_isometry u)
  have "\<exists>s. weyl \<omega> g v = s *s e (symplectic h g)" for g
  proof -
    let ?r = "r (symplectic h g)"
    have "symplectic h (g - ?r) = 0" unfolding add r by simp
    then obtain s where s: "weyl \<omega> (g - ?r) v = s *s v" using par by blast
    have "\<omega> (snd ?r * fst (g - ?r)) *s weyl \<omega> g v = s *s e (symplectic h g)"
      using weyl_mult[of ?r "g - ?r" v] unfolding s weyl_scale e_def by simp
    hence "(1 / \<omega> (snd ?r * fst (g - ?r))) *s (\<omega> (snd ?r * fst (g - ?r)) *s weyl \<omega> g v) = (1 / \<omega> (snd ?r * fst (g - ?r))) *s (s *s e (symplectic h g))" by simp
    hence "weyl \<omega> g v = (1 / \<omega> (snd ?r * fst (g - ?r)) * s) *s e (symplectic h g)" using chi_nonzero by (simp add: vec.scale_scale)
    thus ?thesis ..
  qed
  hence "\<forall>g. \<exists>s. weyl \<omega> g v = s *s e (symplectic h g)" by blast
  from choice[OF this] on show ?thesis by blast
qed

end

text \<open>If $y$ is not a stabilizer state, then no two of the bases are linked.\<close>

lemma orbit_not_linked:
  fixes \<omega> :: "'d::{finite, comm_ring_1} \<Rightarrow> complex" and y :: "complex ^ ('d::{finite, comm_ring_1})"
  assumes p: "prime CARD('d)" and \<omega>: "clock \<omega>" and y: "\<not> stabilizer_state \<omega> y" and h: "h \<noteq> 0"
    and Y: "\<And>g. \<exists>b. b \<noteq> 0 \<and> Y g = b *s weyl \<omega> g y" and B: "\<And>i. basis_on (fibre (symplectic h) i) Y" and iq: "i \<noteq> q"
  shows "\<not> linked (fibre (symplectic h)) Y i q"
proof
  note sym = weyl_overlap[OF p \<omega>]
  have add: "symplectic h (k + g) = symplectic h k + symplectic h g" "symplectic h (k - g) = symplectic h k - symplectic h g" for k g by (simp_all add: symplectic_def algebra_simps)
  assume "linked (fibre (symplectic h)) Y i q"
  then obtain M where M: "diagonal_on (fibre (symplectic h) i) Y M" "diagonal_on (fibre (symplectic h) q) Y M" "\<And>c. M \<noteq> mscale c (mat 1)" unfolding linked_def by blast
  obtain \<beta> where \<beta>: "M = spectral (fibre (symplectic h) i) Y \<beta>" by (rule diagonal_spectral[OF B M(1)])
  obtain \<gamma> where \<gamma>: "M = spectral (fibre (symplectic h) q) Y \<gamma>" by (rule diagonal_spectral[OF B M(2)])
  have eq: "\<beta> g = \<gamma> k" if g: "g \<in> fibre (symplectic h) i" and k: "k \<in> fibre (symplectic h) q" and ov: "cinner y (weyl \<omega> (k - g) y) \<noteq> 0" for g k
  proof -
    obtain a b where ab: "a \<noteq> 0" "Y g = a *s weyl \<omega> g y" "b \<noteq> 0" "Y k = b *s weyl \<omega> k y" using Y[of g] Y[of k] by (elim exE conjE) (rule that; assumption)
    obtain s where "s \<noteq> 0" "cinner (weyl \<omega> g y) (weyl \<omega> k y) = s * cinner y (weyl \<omega> (k - g) y)" using sym by blast
    hence nz: "cinner (Y g) (Y k) \<noteq> 0" using ab ov by (simp add: cinner_scale_left cinner_scale_right)
    have "cinner (Y g) (M *v Y k) = \<beta> g * cinner (Y g) (Y k)" unfolding \<beta> by (rule spectral_coordinate[OF B g])
    moreover have "M *v Y k = \<gamma> k *s Y k" unfolding \<gamma> by (rule spectral_on_basis[OF B k])
    ultimately show ?thesis using nz by (simp add: cinner_scale_right)
  qed
  have y0: "y \<noteq> 0"
  proof
    assume "y = 0"
    hence "weyl \<omega> h y = 0 *s y" by (simp add: weyl_def vec_eq_iff)
    thus False using y h unfolding stabilizer_state_def by blast
  qed
  have "\<exists>u v. u \<noteq> v \<and> symplectic h u = q - i \<and> symplectic h v = q - i \<and> cinner y (weyl \<omega> u y) \<noteq> 0 \<and> cinner y (weyl \<omega> v y) \<noteq> 0"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    let ?F = "fibre (symplectic h) (q - i)"
    have ex: "(\<Sum>k\<in>?F. cinner (Y k) y *s Y k) = y" using B unfolding basis_on_def by blast
    have zero: "cinner (Y k) y = 0" if "cinner y (weyl \<omega> k y) = 0" for k
    proof -
      obtain b where "Y k = b *s weyl \<omega> k y" using Y by blast
      thus ?thesis using cinner_zero_flip[OF that] by (simp add: cinner_scale_left)
    qed
    have "\<exists>u\<in>?F. cinner y (weyl \<omega> u y) \<noteq> 0"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      hence "(\<Sum>k\<in>?F. cinner (Y k) y *s Y k) = 0" using zero by (intro sum.neutral) simp
      thus False using ex y0 by simp
    qed
    then obtain u where u: "u \<in> ?F" "cinner y (weyl \<omega> u y) \<noteq> 0" by blast
    have "cinner (Y k) y *s Y k = (if k = u then cinner (Y u) y *s Y u else 0)" if "k \<in> ?F" for k
    proof (cases "k = u")
      case False
      hence "cinner y (weyl \<omega> k y) = 0" using n u that unfolding fibre_def by blast
      thus ?thesis using False zero by simp
    qed simp
    hence "(\<Sum>k\<in>?F. cinner (Y k) y *s Y k) = (\<Sum>k\<in>?F. if k = u then cinner (Y u) y *s Y u else 0)" by (intro sum.cong) simp_all
    hence yu: "y = cinner (Y u) y *s Y u" unfolding ex using u(1) by simp
    obtain b where b: "Y u = b *s weyl \<omega> u y" using Y by blast
    define a where "a = cinner (Y u) y * b"
    have ya: "y = a *s weyl \<omega> u y" using yu unfolding b a_def by (simp add: vec.scale_scale)
    have "a \<noteq> 0" using ya y0 by auto
    hence "weyl \<omega> u y = (1 / a) *s y" by (subst (2) ya) (simp add: vec.scale_scale)
    moreover have "u \<noteq> 0" using u(1) iq unfolding fibre_def symplectic_def by auto
    ultimately show False using y unfolding stabilizer_state_def by blast
  qed
  then obtain u v where uv: "u \<noteq> v" "symplectic h u = q - i" "symplectic h v = q - i" "cinner y (weyl \<omega> u y) \<noteq> 0" "cinner y (weyl \<omega> v y) \<noteq> 0" by blast
  have "symplectic h (u - v) = 0" unfolding add uv by simp
  then obtain m where m: "u - v = (m * fst h, m * snd h)" using multiples_of[OF p \<omega> _ h] by blast
  have "m \<noteq> 0"
  proof
    assume "m = 0"
    hence "u - v = 0" using m by (simp add: zero_prod_def)
    thus False using uv(1) by simp
  qed
  from residue_inverse[OF p this] obtain m' where m': "m * m' = 1" ..
  have step: "\<beta> (g + (u - v)) = \<beta> g" if g: "g \<in> fibre (symplectic h) i" for g
  proof -
    have gu: "g + (u - v) \<in> fibre (symplectic h) i" using g unfolding fibre_def by (simp add: add uv)
    have k: "g + u \<in> fibre (symplectic h) q" using g unfolding fibre_def by (simp add: add uv)
    have "\<beta> g = \<gamma> (g + u)" by (rule eq[OF g k]) (simp add: uv)
    moreover have "\<beta> (g + (u - v)) = \<gamma> (g + u)" by (rule eq[OF gu k]) (simp add: uv algebra_simps)
    ultimately show ?thesis by simp
  qed
  have steps: "g + (of_nat n * fst (u - v), of_nat n * snd (u - v)) \<in> fibre (symplectic h) i \<and> \<beta> (g + (of_nat n * fst (u - v), of_nat n * snd (u - v))) = \<beta> g"
    if g: "g \<in> fibre (symplectic h) i" for g n
  proof (induction n)
    case 0 show ?case using g by (simp add: zero_prod_def[symmetric])
  next
    case (Suc n)
    let ?k = "g + (of_nat n * fst (u - v), of_nat n * snd (u - v))"
    have A: "g + (of_nat (Suc n) * fst (u - v), of_nat (Suc n) * snd (u - v)) = ?k + (u - v)" by (simp add: prod_eq_iff algebra_simps)
    have "?k + (u - v) \<in> fibre (symplectic h) i" using Suc \<open>symplectic h (u - v) = 0\<close> unfolding fibre_def by (simp add: add)
    moreover have "\<beta> (?k + (u - v)) = \<beta> g" using step[OF Suc[THEN conjunct1]] Suc[THEN conjunct2] by (rule trans)
    ultimately show ?case unfolding A by blast
  qed
  obtain g0 where g0: "g0 \<in> fibre (symplectic h) i" using nonempty_basis[OF B] by blast
  have const: "\<beta> g = \<beta> g0" if g: "g \<in> fibre (symplectic h) i" for g
  proof -
    have "symplectic h (g - g0) = 0" using g g0 unfolding fibre_def by (simp add: add)
    then obtain l where l: "g - g0 = (l * fst h, l * snd h)" using multiples_of[OF p \<omega> _ h] by blast
    obtain n where n: "l * m' = of_nat n" using residue_of_nat[OF p] by blast
    have "l * m' * m = l" by (rule cancel_right(1)[OF p \<omega> m'])
    hence "g - g0 = (of_nat n * fst (u - v), of_nat n * snd (u - v))" unfolding m l n[symmetric] by (simp add: mult.assoc[symmetric])
    hence "g = g0 + (of_nat n * fst (u - v), of_nat n * snd (u - v))" by (simp add: algebra_simps)
    thus ?thesis using steps[OF g0, of n] by simp
  qed
  have "M = mscale (\<beta> g0) (mat 1)"
    by (rule equal_on_basis[OF B[of i]]) (simp add: \<beta> spectral_on_basis[OF B] const mscale_vector)
  thus False using M(3) by blast
qed

text \<open>In prime dimension $d\ge5$ a limit of covariant decompositions as $t\to0$ contains no stabilizer state.\<close>

theorem covariant_limit_no_stabilizer:
  fixes \<omega> :: "'d::{finite, comm_ring_1} \<Rightarrow> complex" and x y :: "nat \<Rightarrow> complex ^ ('d::{finite, comm_ring_1})"
  assumes p: "prime CARD('d)" and d: "5 \<le> CARD('d)" and \<omega>: "clock \<omega>"
    and N: "\<And>n. normal_decomposition (t n) (\<lambda>g. weyl \<omega> g (x n)) (\<lambda>g. weyl \<omega> g (y n))"
    and t: "\<And>n. t n \<noteq> 0" "\<And>n. t n < 1" "\<And>n. - 1 \<le> t n * real CARD('d)" "t \<longlonglongrightarrow> 0"
    and lim: "strict_mono r" "(\<lambda>n. x (r n)) \<longlonglongrightarrow> x0" "(\<lambda>n. y (r n)) \<longlonglongrightarrow> y0"
  shows "\<not> stabilizer_state \<omega> x0 \<and> \<not> stabilizer_state \<omega> y0"
proof -
  have d4: "4 \<le> CARD('d)" "2 \<le> CARD('d)" using d by simp_all
  have W: "(\<lambda>n. weyl \<omega> g (u n)) \<longlonglongrightarrow> weyl \<omega> g v" if "u \<longlonglongrightarrow> v" for u v g
    unfolding weyl_def by (rule vec_tendstoI) (simp, intro tendsto_mult tendsto_const tendsto_vec_nth that)
  have Z: "zero_limit (\<lambda>n. t (r n)) (\<lambda>n g. weyl \<omega> g (x (r n))) (\<lambda>n g. weyl \<omega> g (y (r n))) (\<lambda>g. weyl \<omega> g x0) (\<lambda>g. weyl \<omega> g y0)"
    unfolding zero_limit_def using N t subsequence_limit[OF t(4) lim(1)] W[OF lim(2)] W[OF lim(3)] by blast
  have main: "\<not> stabilizer_state \<omega> u" if Z: "zero_limit t' x' y' (\<lambda>g. weyl \<omega> g u) (\<lambda>g. weyl \<omega> g v)" for t' x' y' u v
  proof
    assume "stabilizer_state \<omega> u"
    then obtain h c where h: "h \<noteq> 0" "weyl \<omega> h u = c *s u" unfolding stabilizer_state_def by blast
    have unit: "cinner u u = 1" "cinner v v = 1" using zero_limit_relations(1,2)[OF Z d4(2), of 0] unfolding weyl_zero[OF p \<omega>] by simp_all
    obtain e s where e: "\<And>i q. cinner (e i) (e q) = (if i = q then 1 else 0)" and s: "\<And>g. weyl \<omega> g u = s g *s e (symplectic h g)"
      using stabilizer_orbit[OF p \<omega> h(2,1) unit(1)] by blast
    show False
    proof (cases "stabilizer_state \<omega> v")
      case True
      then obtain h' c' where h': "h' \<noteq> 0" "weyl \<omega> h' v = c' *s v" unfolding stabilizer_state_def by blast
      obtain f s' where f: "\<And>i q. cinner (f i) (f q) = (if i = q then 1 else 0)" and s': "\<And>g. weyl \<omega> g v = s' g *s f (symplectic h' g)"
        using stabilizer_orbit[OF p \<omega> h'(2,1) unit(2)] by blast
      show False by (rule limit_not_in_two_bases[OF Z d4(1) e f]) (use s s' in blast)+
    next
      case False
      obtain x2 y2 Y where Z2: "zero_limit t' x2 y2 (\<lambda>k. e (symplectic h k)) Y" and Y: "\<And>k. \<exists>b. b \<noteq> 0 \<and> Y k = b *s weyl \<omega> k v"
        using remove_phases[OF Z d4(2), where e = e and c = s and a = "symplectic h", OF e s] by blast
      note B = limit_basis_facts(1)[OF Z2 d4(2) e refl]
      have "\<not> linked (fibre (symplectic h)) (\<lambda>g. weyl \<omega> g v) i q" if "i \<noteq> q" for i q
        using orbit_not_linked[OF p \<omega> False h(1) Y B that] linked_phases[of Y "\<lambda>g. weyl \<omega> g v", OF Y] by blast
      hence E: "{(i, q). i \<noteq> q \<and> linked (fibre (symplectic h)) (\<lambda>g. weyl \<omega> g v) i q} = {}" by blast
      have "((0 :: 'd), 1) \<notin> {(i, q). i \<noteq> q \<and> linked (fibre (symplectic h)) (\<lambda>g. weyl \<omega> g v) i q}\<^sup>*" unfolding E by simp
      from limit_not_disconnected[OF Z d4(1) e s this] show False .
    qed
  qed
  show ?thesis using main[OF Z] main[OF zero_limit_swap[OF Z]] by blast
qed

end

# Rodada 87 · A escolha da poda com sete pais e uma nova família de Sumner

O alvo é demonstrar que todo torneio com $2n-2$ vértices contém toda árvore orientada de ordem $n\ge2$. O ramo residual H3 continua aberto. Nesta rodada provamos lemas condicionais para escolher ou completar uma poda, e a cota de Sumner para uma nova orientação da família de espinha com dois parâmetros. [Problema principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [H3 residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## 1. Fixar a imagem do pai

Retire uma folha, denote a poda por $D$ e seu pai por $p$. Oriente as setas do torneio de modo que uma posição adequada para a última folha seja uma saída de $f(p)$. O conjunto $P$ reúne as imagens atingíveis de $p$ cujo grau no sentido oposto atinge o limiar da rodada 86. Em um contraexemplo, toda imagem do pai pertence a $P$. Quando a poda admite uma imersão fora de qualquer dupla, cada dupla do torneio tem um sucessor comum em $P$. Essas hipóteses são as mesmas para as duas orientações da folha. [Reserva de duplas da rodada 86](../86/Sumner_ReservedPair86.lean)

Se $|P|=7$, cada sítio tem três sucessores e três predecessores em $P$. Os três sucessores de cada sítio formam um triângulo dirigido. Cada dupla interna tem exatamente um sucessor comum e um predecessor comum em $P$. Escolha dois predecessores internos de $v\in P$. Sob falha de extensão, toda cópia da poda que evita essa dupla coloca o pai em $v$, e a hipótese de reserva de duplas fornece tal cópia. [Rigidez](Sumner_SevenRigidity87.lean) · [Existência da poda prescrita, lema pinned_pruning](Sumner_PinnedExample87.lean)

## 2. A escolha do núcleo altera o resultado

Suponha que uma saída de $v$ esteja ocupada por uma folha pendente de outro pai $q$, com $f(q)\in P$. Se essa folha tem o mesmo sentido da folha faltante, uma das duas reservas sempre permite recolocá-la. Para o sentido oposto, o único sítio interno que pode impedir ambas as recolocações é o predecessor comum da dupla. Os lemas mantêm todas as outras imagens da poda. [Trocas de folha](Sumner_PinnedLeaf87.lean)

No torneio de 32 vértices da rodada 86, para **cada** pai elegível $v$ e cada um dos três sucessores internos $c$, há uma poda bloqueada na qual basta mover a folha 9. A folha restante entra em $c$ e os três predecessores de $v$ continuam livres. As 21 cópias cobrem 63 escolhas de pai, dupla de predecessores e destino. No mesmo torneio, para cada um dos sete pais há outra poda bloqueada que também deixa livres os três predecessores. Com as imagens dos vértices 0 a 8 fixas, as folhas 14 e 15 só dispõem de uma saída do pai. A condição de Hall falha já para essas duas folhas, mesmo permitindo recolocar todas as folhas. Assim, o argumento geral ainda precisa garantir a existência de uma escolha favorável do núcleo. [Testemunhas e prova de impossibilidade](Sumner_PinnedExample87.lean) · [Verificação independente](verify87.py)

## 3. Reservar um trio

Dos 35 trios internos, sete são os conjuntos de predecessores dos sete sítios. Os outros 28 não têm sucessor comum em $P$. A existência de uma única poda que evite qualquer um desses 28 trios implica a extensão. Se a poda puder evitar todo conjunto de até três vértices, então qualquer contraexemplo terá pelo menos 15 pais elegíveis. De fato, os sucessores de cada sítio em $P$ cobrem duplas e são pelo menos sete. A soma dos graus em $P$ fornece o limite. Uma cota universal de $2n-5$ para a poda em um problema de ordem $n$ garante essas três reservas. Para a árvore de 17 vértices do exemplo, a cota já demonstrada de 26 para a poda deixa até seis posições prescritas livres em um torneio de ordem 32. [Contagem e critérios de extensão](Sumner_TripleReserve87.lean) · [Calibração](Sumner_PinnedExample87.lean)

A contagem formal de 15 é elementar. A literatura dá 19 como a ordem mínima de um torneio com a propriedade $S_3$ de Schütte. Sob a mesma reserva de todos os trios, a propriedade aplica-se ao torneio induzido em $P$, invertendo todas as setas conforme a convenção. Isso estende o limite de exclusão de 14 a 18 como corolário bibliográfico informal. A formalização desta rodada prova o limite 14 e independe do teorema de Szekeres. [Javier, Llano e Zuazua, introdução e referências](https://cdm.ucalgary.ca/article/download/78881/58831/277078)

## 4. Sete inversões da espinha

A árvore tem $n=17+r+s$ vértices. Acrescentam-se $r$ folhas que apontam para 0 e $s$ folhas que partem de 8. Mantivemos o restante da árvore e invertemos uma aresta de cada vez. Em $r=s=3$ há 23 vértices, 14 folhas e o alvo de Sumner é 44. O critério público para poucas folhas requer $3k\le n+3$, enquanto aqui $42>26$. A coluna central mostra o menor valor da estimativa enraizada $n+k+\gamma-1$ da prova de H2, considerando as 23 raízes e os dois sentidos. A última coluna dá cotas universais suficientes, cada uma formalizada em Lean. [Prova pública de H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2) · [Certificados dos pivôs](Sumner_SpineCertificates87.lean)

| Aresta original e inversão | Estimativa enraizada | Cota por pivôs |
| --- | ---: | ---: |
| $1\to0$ passa a $0\to1$ | 47 | 36 |
| $2\to1$ passa a $1\to2$ | 48 | 38 |
| $2\to3$ passa a $3\to2$ | 46 | 36 |
| $5\to4$ passa a $4\to5$ | 46 | 36 |
| $6\to5$ passa a $5\to6$ | 46 | 36 |
| $6\to7$ passa a $7\to6$ | 48 | 37 |
| $7\to8$ passa a $8\to7$ | 48 | 39 |

Para a **primeira inversão**, provamos $2n-2$ para todos os inteiros $r,s\ge0$ independentes. A prova escolhe qual dos dois pivôs estender por último. Com $a=r+1$ e $b=s+2$, uma ordem cobre $a+3\le b$ e a outra cobre $b\le a+3$. Quando $s\ge r+3$, basta $2n-3$. Em consequência, na árvore completa com $s\ge r+4$, podar uma folha extra que sai de 8 dá uma poda que cabe em $2n-5$. Esta é uma aplicação infinita do critério de três reservas. Os lemas verificam a alteração de uma única aresta tanto na família inteira, por identificação de todos os rótulos, quanto nas sete árvores concretas. [Família e identificação das orientações](Sumner_SpineFamily87.lean) · [Critério de dois pivôs da rodada 59](../59/Sumner_TwoPivotCriterion.lean)

## Validação e próximo passo

Consultamos o enunciado de Sumner, a redução residual e a prova pública de H2, o trabalho citado sobre $S_2$ e $S_3$, as provas locais de poda, pivôs e famílias das rodadas 59 e 83–86 e os resultados de contagem de conjuntos finitos e de vizinhanças da Mathlib. Os lemas reaproveitam a cobertura de duplas, a recolocação de uma folha e os certificados de subárvores dessas rodadas. A avaliação numérica da estimativa enraizada foi repetida por código independente. Com os módulos do projeto compilados, o arquivo de auditoria executa 313 comandos `#print axioms`. A revalidação parte dos módulos anteriores, e `python3 rodadas/87/verify87.py` reconstrói os testes finitos diretamente a partir dos arquivos Lean. [Auditoria de axiomas](Sumner_Audit87.lean) · [Revalidação pelo kernel](Sumner_Replay87.lean) · [Log](verification.log)

O próximo passo para H3 é comparar duas podas com o mesmo pai e as mesmas duas reservas, permitindo alterar pelo menos um vértice do núcleo. Procuramos uma cópia que aumente o número de saídas disponíveis ao par de folhas em conflito ou evite um dos 28 trios. Para as famílias explícitas, seis das sete inversões triadas ainda aguardam uma prova para todos os parâmetros.

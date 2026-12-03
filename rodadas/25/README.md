# Rodada 25 · Oito e nove posições antes de prolongar a ponta

**Uma ou duas subdivisões do arco u₁ → u₂ preservam a cota de 2n − 15 para a família com duas folhas de sentidos opostos em v.** Com uma subdivisão, a árvore de 21 vértices está em todo torneio de ordem pelo menos 27. Com duas, a de 22 está em todo torneio de ordem pelo menos 29. A primeira árvore tem a folha interna em posição diferente daquela de 21 vértices da rodada 24. A conjectura de Sumner pede uma cópia de toda árvore orientada de ordem n em todo torneio de ordem 2n − 2. [Árvore de partida](../23/Sumner_TwentyLabels.lean) · [Rodada 24](../24/README.md) · [Teoremas desta rodada](Sumner_InteriorFamilies.lean)

## Árvore e cotas

Parta do ramo p → g ← y, g → u₁ → u₂ → u₃, x → u₂, p → c, a → c ← b e c → z. Insira **s** vértices no arco u₁ → u₂ e prolongue u₃ por **r** vértices em caminho dirigido. A última posição desse caminho é a ponta. Acrescente ponta → v ← w ← h, quatro folhas entrando em h e duas folhas em v, uma entrando e outra saindo. A árvore tem n = 20 + s + r vértices.

| Subdivisões s antes de u₂ | Marcas suficientes e necessárias para localizar a ponta | Ordem suficiente para o ramo marcado | Ordem suficiente para a árvore inteira |
|---:|---:|---:|---:|
| 1 | 8 + r | 18 + 2r | 27 + 2r |
| 2 | 9 + r | 20 + 2r | 29 + 2r |

Os resultados valem para todo r ≥ 0 e para qualquer conjunto de marcas do tamanho indicado. A obstrução com uma marca a menos usa o segmento inicial de um torneio transitivo arbitrariamente grande. A ponta tem de vir depois de todos os seus antecessores na árvore. A otimalidade das duas colunas de **ordens** permanece aberta. O teorema `one_out` cobre também qualquer quantidade de folhas entrando em v, mantendo uma folha saindo. [Cota inferior, ordens e extensão à árvore](Sumner_WindowBounds.lean)

## O que permitiu avançar

Em uma ordem mediana, escolha as primeiras oito ou nove marcas. O esqueleto ocupa todas elas e admite a ponta exatamente na última. Verificamos uma hipótese local mais fraca para esses dois tamanhos. Basta que vértices consecutivos formem um caminho e que mover uma extremidade de qualquer intervalo para a outra ponta nunca reduza o número de arcos voltados para trás. Assim, podemos usar as r marcas seguintes para prolongar o caminho sem mexer no encaixe escolhido. O argumento de graus coloca os quatro vértices restantes do ramo. [Movimentos de intervalo](Sumner_IntervalMoves.lean) · [Oito posições](Sumner_InteriorEight.lean) · [Nove posições](Sumner_InteriorNine.lean) · [Prolongamento](Sumner_WindowPrefix.lean) · [Argumento de graus](Sumner_WindowGrowth.lean)

A tentativa de encaixar a primeira bifurcação separadamente esbarra numa obstrução em **todo tamanho**. Oriente um triângulo cíclico para todos os vértices de uma parte transitiva. O vértice g, que precisa receber de dois vértices distintos, só pode ficar na parte transitiva. Todo o caminho que sai dele também fica ali. Para o encaixe ser gerador, as duas folhas iniciais precisariam cobrir os três vértices do triângulo. A obstrução aparece, com todas as setas invertidas, nos exemplos de Naia. [Formalização](Sumner_ForkObstruction.lean) · [Exemplo da literatura](https://users.ime.usp.br/~tassio/files/18-icgt-naia.pdf)

**Próxima pergunta.** Para s arbitrário, podemos escolher simultaneamente os lugares de p, y e da folha x, reservando para x o terceiro vértice de um triângulo inicial quando ele aponta para u₂? A primeira dificuldade concreta é o caso em que essa seta aponta no sentido contrário.

## Verificação e registro

O Lean 4.8.0 compilou os nove módulos com a Mathlib v4.8.0 do projeto. A auditoria por `#print axioms` examinou 27 teoremas. O núcleo rechecou 1.031 declarações. As dependências se limitaram a propext, Classical.choice e Quot.sound. Na busca independente, todas as **84.232** orientações de ordem 8 e as **4.532.198** de ordem 9 que satisfazem as condições locais admitiram o encaixe com ponta prescrita. Também foram testados 1.120 encaixes com marcas, oito obstruções transitivas e 1.120 encaixes de árvores completas. [Auditoria](Sumner_Audit25.lean) · [Rechecagem no núcleo](Sumner_Replay25.lean) · [Verificação independente](check_windows.cpp) · [Registro da execução](verification.log)

Consultei o mural do problema, o repositório, a Mathlib v4.8.0, os PRs de Formal Conjectures e os trabalhos sobre ordens medianas e árvores com poucas folhas. Havet e Thomassé usam ordens medianas para arborescências. Benford e Montgomery dão n + k − 2 para k folhas fixas e n suficientemente grande. A busca não identificou os dois lemas com ponta prescrita e contagem exata de marcas desta rodada. A prioridade bibliográfica segue indeterminada. O plano foi registrado como #1157772 no mural. [Havet e Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf) · [Benford e Montgomery](https://wrap.warwick.ac.uk/id/eprint/166597/) · [Cota geral de 2026](https://arxiv.org/abs/2608.11667) · [Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

Para reproduzir a partir da raiz do repositório com o ambiente da rodada 09 preparado, execute

```sh
cd rodadas/09
lake env bash ../25/recheck.sh
```

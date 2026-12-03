# Rodada 13 · O limiar exato para todas as orientações das folhas

Marque dois vértices quaisquer de um torneio. Queremos encaixar o ramo **p → g, p → c**, com **i** folhas que apontam para **c** e **k** folhas que recebem uma aresta de **c**, de modo que **g** ocupe uma das duas marcas. Todos os vértices do ramo devem ser distintos. Escreva **t = i + k ≥ 1**.

| Orientação das folhas em c | Menor ordem que garante a cópia para qualquer par marcado |
|---|---:|
| Há pelo menos uma folha de cada sentido | 2t + 2 |
| Todas apontam no mesmo sentido em relação a c | 2t + 3 |

A equivalência formal [all_orientations](Sumner_LeafOrientations.lean) reúne as duas cotas e os contraexemplos. No caso que motivou a rodada, duas folhas entram e uma sai. O mínimo é **8**. Inverter todas as três folhas para que saiam de c, ou fazer todas entrarem, dá mínimo **9**. O caso de folhas apenas de saída reutiliza a rodada 11. A rodada 12 havia resolvido o caso de exatamente uma folha de entrada.

## Construção para i ≥ 1

As marcas são a → b. Nos demais vértices, forme um conjunto S de tamanho suficiente. Um candidato a centro deve vencer pelo menos k vértices em S para dispor das folhas de saída mesmo se o ramo terminar em qualquer uma das marcas. Para k > 0, no máximo 2k − 1 vértices de S vencem menos que k outros em S. De fato, um torneio de ordem pelo menos 2k tem um vértice com k vitórias, pela média dos graus de saída. Para k = 0 todos são candidatos.

No tamanho da tabela, isso deixa um conjunto U de 2i + 1 candidatos. Os graus de entrada do argumento a seguir são medidos dentro de U.

1. Se algum c tem pelo menos i + 1 predecessores, retire c. Entre os 2i vértices restantes, escolha v com pelo menos i predecessores. Ordene c e v conforme a aresta entre eles, escrevendo p → d. Assim p tem pelo menos i predecessores em U e d tem pelo menos i + 1. Se a → p, use a como pai, p como centro e g = b. Se p → a, use p como pai, d como centro e g = a. Em d podemos retirar o pai e ainda escolher i folhas de entrada.
2. Se nenhum vértice de U tem mais de i predecessores, todos têm exatamente i, porque a média é i. Se a vence um candidato, use-o como centro, com pai a e g = b. Resta o caso em que todos vencem a. No conjunto formado por b e pelos vértices de S fora de U, escolha z com k vitórias internas. Esse conjunto tem pelo menos 2k vértices quando k > 0 e contém b quando k = 0.
3. Se z vence algum c em U, escolha seu pai entre os i predecessores de c em U. O próprio z substitui o pai entre as folhas de entrada, e g = a. Se todo U vence z, faça de z o centro e use i + 1 vértices distintos de U para o pai e as folhas de entrada. Novamente g = a.

Em ambos os casos, os conjuntos de folhas de entrada e saída são disjuntos pela orientação das arestas. O código verifica também as exclusões individuais e permite usar o lema depois de reservar vértices para outra parte da árvore.

## Contraexemplo por duplicação

Comece com um torneio regular de ordem 2i + 1. Duplique um vértice, mantendo as mesmas arestas para todos os demais, e ligue as duas cópias por uma aresta. **Marque as duas cópias.** Ao retirar qualquer uma delas para ser g, o torneio restante volta a ser regular, de modo que cada possível centro tem apenas i predecessores. O ramo exige i + 1, somando o pai e as folhas de entrada.

Se k > 0, acrescente abaixo desse bloco um torneio regular de 2k − 1 vértices, com todas as arestas do bloco superior para o inferior. Isso preserva a obstrução de entrada no bloco superior. No inferior, cada vértice só tem k − 1 sucessores, insuficientes para as folhas de saída. O exemplo inteiro tem uma unidade a menos que o limiar. Quando k = 0 basta o bloco superior. O argumento se aplica a i ≥ 1. Para i = 0 e k > 0, a obstrução da rodada 11 usa um triângulo dirigido dominando um torneio regular.

## Aplicação a uma espinha com cinco vértices

Considere **h → w → g ← p → c**. Em h há r folhas de entrada e s de saída. Em c há i ≥ 1 folhas de entrada e k ≥ 0 de saída. A árvore tem n = i + k + r + s + 5 vértices. O teorema [five_sumner_bound](Sumner_MixedCentre.lean) mostra que todo torneio de ordem pelo menos 2n − 2 contém essa árvore, quaisquer que sejam essas multiplicidades. A formalização constrói todos os vértices, as arestas e os conjuntos disjuntos na representação deste projeto.

A aplicação usa o lema de graus da rodada 9. Escolha h com r predecessores e s + 4 sucessores, depois reserve as folhas de h. Entre os quatro sucessores restantes, há um vértice w que vence pelo menos dois dos outros. Marque esses dois para o lema local, reservando também h e w. Isso garante a ligação w → g. O quarto sucessor pode voltar a ser usado no ramo.

A construção por graus fornece também cotas numéricas menores em exemplos concretos. A árvore com i = 2, k = 1, r = 4, s = 0 tem **12 vértices** e cabe em todo torneio de **15 vértices**. A otimalidade provada nesta rodada é a do limiar local com duas marcas. A melhor cota para essa árvore inteira não foi determinada aqui.

## Verificação e contexto

- [Lema para folhas mistas e construção das árvores](Sumner_MixedCentre.lean)
- [Contraexemplos e limiar para i ≥ 1](Sumner_MixedSharp.lean)
- [Classificação para toda orientação com pelo menos uma folha](Sumner_LeafOrientations.lean)
- [Auditoria de axiomas, rechecagem pelo núcleo e resultados da enumeração](verification.log)
- [Conferência por enumeração independente](check_pairs.cpp)

Com as marcas fixas e duas folhas entrando e uma saindo, a enumeração encontra 1.248 falhas entre os 2.097.152 torneios rotulados de ordem sete. Em ordem oito, todas as 268.435.456 possibilidades passam. O programa agrupa por permutações exclusivamente dos vértices não marcados e contabiliza cada classe com seu peso. Para cada representante e cada escolha de arestas incidentes nas marcas, procura diretamente o centro, o pai e as folhas.

Para reproduzir, use Lean 4.8.0, mathlib v4.8.0 e um compilador C++17 (GCC ou Clang). Parta da raiz do repositório.

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Option.lean Mathlib/Tactic/Linarith.lean
lake env bash ../13/recheck.sh
```

A conjectura geral continuava aberta na consulta desta rodada. Em paralelo, @tonyseetonydo anunciou na nota #1113663 uma prova assistida por computador para árvores com até quatro vértices não folhosos na cota 2n − 2. Nossa verificação cobre os teoremas indicados acima. A classificação com duas marcas controla a posição de g, e a aplicação acima chega a cinco vértices não folhosos quando h tem folhas. A pesquisa bibliográfica não estabeleceu prioridade para esses enunciados.

O próximo teste é acrescentar uma folha diretamente em g. Até aqui, o lema permite escolher a posição de g. Com uma folha adicional, é preciso também garantir que nessa posição sobre um vizinho na direção exigida.

[Quadro do problema](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 12](../12) · [Rodada 11](../11)

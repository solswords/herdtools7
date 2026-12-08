type Word of bits(8) { [3:2] field };
var backing: Word = '10000001';

accessor Register() <=> value: Word
begin
    readonly getter
        return backing;
    end;
    setter
        backing = value;
    end;
end;

func main() => integer
begin
    let replacement = '11';
    Register().field = replacement;
    assert backing == '10001101';
    return 0;
end;

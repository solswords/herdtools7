var _SP_EL0: bits(64) = '0000000000000000000000000000000000000000000000000000000000001000';
var _PC: bits(64) = '0000000000000000000000000000000000000000000000000000000000000011';

func main() => integer
begin
    let address = _SP_EL0;
    let data = read_memory{64}(address);
    _SP_EL0 = '' :: data;
    _PC = data[0+:32] :: data[32+:32];
    return 0;
end;
